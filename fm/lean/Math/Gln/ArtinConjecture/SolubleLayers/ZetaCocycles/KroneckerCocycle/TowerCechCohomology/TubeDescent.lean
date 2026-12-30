import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.LevelCochains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.HahnBanach
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.TowerCechCohomology
open CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n I : Type} [Fintype n]
  {U U' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L L' : Submodule ℤ (n × X.Φ → ℂ)}
  {g g' τ τ' : Set (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {B B' : Submodule (𝓞 k) (n → Af k)} {r : ℕ}

variable (p) in
theorem exists_retraction : ∃ ρ : ℂ_[p] →+ ℂ_[p], (∀ x, ‖x‖ ≤ 1 → ρ x ∈ Witt p) ∧
    ∀ w ∈ Witt p, ρ w = w ∧ (∀ x, ρ (x * w) = ρ x * w) ∧ ∀ x, ‖x‖ ≤ ‖w‖ → ‖ρ x‖ ≤ ‖w‖ := by
  obtain ⟨ρ, h1, h2, h3⟩ := PadicKroneckerClass.exists_factor (p := p) .id .id (Witt p).toAddSubgroup
    ⟨⟨⟨{x | ‖x‖ ≤ 1}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simp⟩, by simp⟩
    (fun _ a _ b => (Witt p).mul_mem a b) (fun w a x b => (norm_mul w x).trans_le (mul_le_one₀ (PadicKroneckerClass.witt_le a) (norm_nonneg _) b))
    fun x w _ _ a b => ⟨a, (norm_mul w x).trans_le (mul_le_of_le_one_right (norm_nonneg _) b)⟩
  refine ⟨ρ, h2, fun w hw => ⟨h3 w hw, by simpa [mul_comm] using h1 w hw, fun x h => ?_⟩⟩
  rcases eq_or_ne w 0 with rfl | w0
  · simp [show x = 0 by simpa using h]
  rw [← mul_div_cancel₀ x w0, ← smul_eq_mul, h1 w hw, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicKroneckerClass.witt_le (h2 _ ((norm_div x w).trans_le (div_le_one_of_le₀ h (norm_nonneg _)))))

theorem sec_smul (h : X.IsTube U) {a : ℂ_[p]} (ha : a ∈ R) (f : F ∈ X.sec R U) : a • F ∈ X.sec R U :=
  ⟨(h.const_mem ha).1.mul f.1, fun x hx => R.mul_mem ha (f.2 x hx)⟩

variable (R) in
def tubeSectionsAddSubgroup (h : X.IsTube U) : AddSubgroup ((n → Af k) → ℂ_[p]) :=
  ⟨⟨⟨X.sec R U, fun a b => ⟨a.1.add b.1, fun x hx => R.add_mem (a.2 x hx) (b.2 x hx)⟩⟩, h.const_mem R.zero_mem⟩,
    fun {F} f => neg_one_smul ℂ_[p] F ▸ sec_smul h (neg_mem R.one_mem) f⟩

theorem sec_closed (cl : IsClosed (R : Set ℂ_[p])) (h : ∀ ε > 0, ∃ G ∈ X.sec R U, ∀ x ∈ U', ‖F x - G x‖ ≤ ε) (le : U' ⊆ X.core U)
    (ge : U ∩ zeroAt X.conn ⊆ U') : X.IsLimit U' F ∧ ∀ x ∈ U ∩ zeroAt X.conn, F x ∈ R := by
  refine ⟨fun ε e => ?_, fun x hx => cl.closure_subset ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε e => ?_)⟩ <;>
    obtain ⟨H, m, h⟩ := h ε e
  · obtain ⟨L, a, c, G, b, d, f⟩ := lim_mono m.1 le ε e
    exact ⟨L, a, c, G, b, d, fun x hx => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h x hx) (f x hx))⟩
  · exact ⟨H x, m.2 x hx, mem_closedBall_iff_norm'.2 (h x (ge hx))⟩

variable {V : List I → Set (n → Af k)} {S : List I → Set ((n → Af k) → ℂ_[p])} {𝒮 : Subring ℂ_[p] → List I → Set ((n → Af k) → ℂ_[p])}

variable (X V 𝒮) in
structure IsSec : Prop where
  anti : ∀ {s t}, s ⊆ t → V t ⊆ V s
  cases : ∀ s, (s = [] ∧ ∀ R, 𝒮 R s = {0}) ∨ (X.IsTube (V s) ∧ ∀ R, 𝒮 R s = X.sec R (V s))

theorem IsSec.cx (h : IsSec X V 𝒮) (R) : Cx (𝒮 R) := by
  have z (s : List I) : 0 ∈ 𝒮 R s := by rcases h.2 s with ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]; exacts [rfl, (tubeSectionsAddSubgroup R t).zero_mem]
  refine ⟨z, fun s => ?_, fun {s t} le => ?_⟩ <;> rcases h.2 s with ⟨-, e⟩ | ⟨u, e⟩
  · simp [e]
  · rw [e]; exact fun _ a _ b => (tubeSectionsAddSubgroup R u).sub_mem a b
  · simp [e, z]
  rcases h.2 t with ⟨rfl, -⟩ | ⟨-, e'⟩
  · rw [List.subset_nil.1 le]
  · rw [e, e']; exact fun F f => ⟨lim_mono f.1 (inter_subset_inter_left _ (h.1 le)), fun x hx => f.2 x ⟨h.1 le hx.1, hx.2⟩⟩

theorem IsSec.exact [Finite I] (h : IsSec X V 𝒮) (hS : Cx S) (le : ∀ s, S s ⊆ 𝒮 ⊤ s) (ex : ∀ a ≠ 0, BEx r S S (fun s => X.core (V s)) a)
    (hR : R = Witt p ∨ R = ⊤) {a} (ha : a ∈ R) (c : List I → (n → Af k) → ℂ_[p]) (hc : ∀ s, s.length = r → c s ∈ S s ∧ c s ∈ 𝒮 R s)
    (z : ∀ s, s.length = r + 1 → cob c s ∈ sm a (X.core (V s))) : ∃ u : List I → (n → Af k) → ℂ_[p],
    (∀ s, s.length + 1 = r → u s ∈ 𝒮 R s) ∧ ∀ s, s.length = r → c s - cob u s ∈ sm a (X.core (V s)) := by
  have hV {s t : List I} (le : s ⊆ t) : X.core (V t) ⊆ X.core (V s) := inter_subset_inter_left _ (h.1 le)
  have b : BEx r S (𝒮 ⊤) (fun s => X.core (V s)) a := fun b b0 c hc z => by
    obtain ⟨u, h1, h2⟩ := bEx_of_ne (S' := fun s => {F | ∃ G ∈ 𝒮 ⊤ s, ∀ x ∈ X.core (V s), G x = F x}) hS hV (fun s F f => by
      rcases h.2 s with ⟨-, e⟩ | ⟨-, e⟩
      · refine ⟨0, (h.cx _).zero s, fun x hx => eq_of_forall_dist_le fun ε h => ?_⟩
        obtain ⟨G, m, h⟩ := f ε h
        simpa [show G = 0 from (e _).le (le s m)] using h x hx
      · exact ⟨F, (e _).ge (sec_closed (R := ⊤) isClosed_univ (fun ε h => (f ε h).imp fun G g => ⟨(e _).le (le s g.1), g.2⟩) le_rfl etale_subset), fun _ _ => rfl⟩)
      ex a b b0 c hc z
    choose! v hv e using fun s l => (h1 s l).1
    refine ⟨v, fun s l => ⟨hv s l, fun x hx => e s l x hx ▸ (h1 s l).2 x hx⟩, fun s l x hx => le_trans (le_of_eq ?_) (h2 s l x hx)⟩
    simp only [Pi.sub_apply, cob_apply]
    rw [cob_congr fun t sub k => e t (k.trans l) x (hV sub hx)]
  rcases hR.symm with rfl | rfl
  · refine b.exact (fun s F f => ?_) c (fun s l => (hc s l).1) z
    rcases h.2 s with ⟨-, e⟩ | ⟨-, e⟩
    exacts [⟨0, by simp [show F = 0 from (e _).le (le s f)]⟩, ((e _).le (le s f)).1.bounded]
  obtain ⟨ρ, r1, r2⟩ := exists_retraction p
  refine b.descend hV (h.cx _) ρ (r2 a ha).2.2 (zeroAt X.conn) (fun s => ?_) (fun s => ?_) (fun s => ?_) c hc z <;>
    rcases h.2 s with ⟨-, e⟩ | ⟨t, e⟩ <;> simp only [e]
  · simp
  · exact fun F f x hx => ⟨(r2 _ (f.2 x ⟨hx.1.1, hx.2⟩)).1, PadicKroneckerClass.witt_le (f.2 x ⟨hx.1.1, hx.2⟩)⟩
  · simp
  · exact fun F f a b x hx => t.norm_le ⟨x, hx.1⟩ f.1 etale_subset (fun y hy => b y ⟨etale_subset hy, hy.2⟩) x hx
  · simp
  intro F f b
  have := sec_closed (X := X) (U := V s) (F := fun x => ρ (F x)) PadicKroneckerClass.witt_closed (fun ε e => by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e (PadicKroneckerClass.p_lt (p := p))
    obtain ⟨m, c, G, h1, h2⟩ := t.exists_witt f b (norm_pos_iff.2 (pow_ne_zero j (Nat.cast_ne_zero (R := ℂ_[p]) |>.2 hp.out.ne_zero)))
    refine ⟨∑ i, ρ (c i) • G i, (tubeSectionsAddSubgroup _ t).sum_mem fun i _ => sec_smul t (r1 _ ((h1 i).1.trans norm_one.le)) (h1 i).2, fun x hx => le_trans ?_ hj.le⟩
    simpa [fun i => (r2 _ ((h1 i).2.2 x hx)).2.1] using (r2 _ (pow_mem (natCast_mem _ p) j)).2.2 _ (h2 x (etale_subset hx))) etale_subset le_rfl
  obtain ⟨G, l, e⟩ := t.exists_extension this.1
  exact ⟨G, ⟨lim_mono l inter_subset_left, fun x hx => e hx ▸ this.2 x hx⟩, fun x hx => (e ⟨hx.1.1, hx.2⟩).symm⟩

theorem step {g τ : List I → Set (n × X.Φ → ℂ)} {𝒢 : List I → Set ((n × X.Φ → ℂ) → ℂ)} {a : ℂ} (hV : ∀ {s t}, s ⊆ t → V t ⊆ V s)
    (ch : ∀ s, r ≤ s.length → IsLevelChart L (g s) (τ s) (V s)) (ex : ExactAt 𝒢 (fun s => X.small a (τ s)) r)
    (out : ∀ s, ∀ G ∈ 𝒢 s, ∃ F, (F ∈ S s ∧ F ∈ sm (X.ι 1) (X.core (V s))) ∧ ∀ U, X.IsTube U → U ⊆ V s → IsAvatarOn U F G)
    (F : List I → (n → Af k) → ℂ_[p]) (h : ∀ s, s.length = r → ∃ G ∈ 𝒢 s, IsAvatarOn (V s) (F s) G)
    (z : ∀ s, s.length = r + 1 → cob F s ∈ sm (X.ι a) (X.core (V s))) : ∃ u : List I → (n → Af k) → ℂ_[p],
    (∀ s, s.length + 1 = r → u s ∈ S s ∧ u s ∈ sm (X.ι 1) (X.core (V s))) ∧ ∀ s, s.length = r → F s - cob u s ∈ sm (X.ι a) (X.core (V s)) := by
  choose! G hG v using h
  obtain ⟨H, h1, h2⟩ := ex G hG fun s l => have c := ch s (by omega)
    (c.mem_small_iff_of_isAvatarOn (isAvatarOn_coboundary c.isTube fun t sub k => (v t (by omega)).mono (hV sub)) a).1 (z s l)
  choose! u hu w using fun s l => out s _ (h1 s l)
  refine ⟨u, hu, fun s l => ((ch s l.ge).mem_small_iff_of_isAvatarOn ?_ a).2 (h2 s l)⟩
  have t := (ch s l.ge).isTube
  have b := isAvatarOn_coboundary (F := u) (G := H) (s := s) t fun q sub k => w q (k.trans l) _ t (hV sub)
  exact ⟨(congrArg (X.IsLimit _) (funext fun x => by simp [sub_eq_add_neg])).mp ((v s l).1.add ((lim_const t (-1)).mul b.1)),
    fun x hx => by simp [(v s l).2 x hx, b.2 x hx]⟩

variable {W : I → Set (n → Af k)} {Z : Set (n → Af k)}

theorem tube_meet (h₀ : X.IsTube U) (h : ∀ i, X.IsTube (W i)) (s : List I) : X.IsTube (U ∩ meet W s) := by
  induction s with
  | nil => simpa
  | cons i s ih => rw [meet_cons, inter_left_comm]; exact (h i).inter ih

theorem isSec_aug (h₀ : X.IsTube U) (h : ∀ i, X.IsTube (W i)) : IsSec X (fun s => U ∩ meet W s) fun R s => X.sec R (U ∩ meet W s) :=
  ⟨fun le => inter_subset_inter_right _ (meet_anti le), fun s => .inr ⟨tube_meet h₀ h s, fun _ => rfl⟩⟩

theorem bEx_tube [Finite I] (h₀ : X.IsTube U) (h : ∀ i, X.IsTube (W i)) (hZ : X.IsFin Z) (cov : ∀ x ∈ U, x ∉ Z → ∃ i, x ∈ W i)
    (hr : Z = ∅ ∨ r < dim k n) : ∀ a ≠ 0,
    BEx r (fun s => X.sec ⊤ (U ∩ meet W s)) (fun s => X.sec ⊤ (U ∩ meet W s)) (fun s => X.core (U ∩ meet W s)) a := by
  have P := isSec_aug h₀ h
  refine bEx_of_one X (fun s a _ => sec_smul (tube_meet h₀ h s) (Subring.mem_top a)) (P.cx ⊤).zero fun a a0 a1 c hc b z => ?_
  obtain ⟨L₀, g, τ, hL, ch⟩ := exists_common (X := X) (U := fun i : Option I => i.elim U W) (Option.rec h₀ h)
  have ch' (s : List I) : IsLevelChart L₀ _ _ (U ∩ meet W s) := (ch none).meet (fun i => ch (some i)) s
  obtain ⟨L, B, G, l, -, le, hG⟩ := exists_cochain hL (fun s _ => ch' s) hc a0 univ_mem
  replace ch' := fun s => (ch' s).down l.level le
  choose d e1 e2 _ using fun i => ((ch i).down l.level le).2
  obtain rfl : (fun i => (d i).gen) = g := funext e1
  obtain rfl : (fun i => (d i).tube) = τ := funext e2
  obtain ⟨q, q1, q2⟩ : ∃ q : Finset (n → k), (Z = ∅ → q = ∅) ∧ ∀ z, X.co z ∈ Z → ∃ x ∈ q, X.IsConn L (z - x) := by
    by_cases e : Z = ∅
    · exact ⟨∅, by simp [e]⟩
    obtain ⟨Z₀, cp, -, rfl⟩ := hZ
    obtain ⟨q, hq⟩ := cp.elim_finite_subcover (fun x => (· - X.co x) ⁻¹' B) (fun x => l.isOpen.preimage (continuous_sub_right _))
      fun z _ => mem_iUnion.2 ((dense X).exists_mem_open (l.isOpen.preimage (continuous_sub_left z)) ⟨z, by simp⟩)
    refine ⟨q, fun h => (e h).elim, fun z ⟨y, hy, e⟩ => ?_⟩
    obtain ⟨x, hx, m⟩ := mem_iUnion₂.1 (hq hy)
    exact ⟨x, hx, (l.conn _).2 ⟨y - X.co x, m, by rwa [map_sub, sub_sub_sub_cancel_right]⟩⟩
  obtain ⟨b', z'⟩ := near_cochain (V := fun s => U ∩ meet W s) P.anti a1 (fun s l => (hG s l).2) b z
  obtain ⟨u, h1, h2⟩ := step (V := fun s => U ∩ meet W s) (S := fun s => X.sec ⊤ (U ∩ meet W s))
    (𝒢 := fun s => bundle (1 : AddChar L ℂ) ((d none).gen ∩ meet (fun i => (d (some i)).gen) s) ∩ X.small 1 ((d none).tube ∩ meet (fun i => (d (some i)).tube) s))
    P.anti (fun s _ => ch' s) (Depth.exactAt_chart l.level (d none) (fun i => d (some i)) q (fun z hz => (em' (X.co z ∈ Z)).imp
      (fun e => (cov _ (((ch none).mem z).2 hz) e).imp fun i => ((ch (some i)).mem z).1) (q2 z)) 1 ((map_ne_zero _).1 a0) (hr.imp_left q1))
    (fun s G m => have v := (ch' s).isAvatarOn_avatar_of_mem_bundle m.1; ⟨_, ⟨v.sec, ((ch' s).mem_small_iff_of_isAvatarOn v 1).2 m.2⟩, fun _ _ => v.mono⟩) (fun s => X.padicAvatar₂ (G s))
    (fun s e => have v := (ch' s).av l.level.tors (hG s e).1; ⟨G s, ⟨⟨⟨L, le_rfl, (hG s e).1⟩, fun a z hz =>
      ((hG s e).1.periodic a.2 hz (((ch' s).isAff.add_mem_iff a.2).2 hz)).trans (one_mul _).symm⟩, ((ch' s).mem_small_iff_of_isAvatarOn v 1).1 (b' s e)⟩, v⟩) z'
  exact ⟨u, h1, fun s e => by simpa only [sub_add_sub_cancel] using add_mem (hG s e).2 (h2 s e)⟩

theorem exactAt_local (hR : R = Witt p ∨ R = ⊤) (h₀ : X.IsTube U) (h : ∀ i, X.IsTube (W i)) (hZ : X.IsFin Z)
    (hc : ∃ s : Finset I, U \ Z ⊆ ⋃ i ∈ s, W i) {a : ℂ_[p]} (ha : a ∈ R) (hr : Z = ∅ ∨ r < dim k n) :
    ExactAt (fun s => X.sec R (U ∩ meet W s)) (fun s => {F | ∀ x ∈ X.core (U ∩ meet W s), ‖F x‖ ≤ ‖a‖}) r := by
  obtain ⟨q, hq⟩ := hc
  refine exactAt_of_sub ((isSec_aug h₀ h).cx R) (cx_setOf_norm_le (fun le => inter_subset_inter_left _ ((isSec_aug h₀ h).1 le)) a) (fun i : q => i.1) fun s j l => ?_
  have e (t : List I) : meet W (s ++ t) = meet W s ∩ meet W t := Set.ext fun _ => List.forall_mem_append
  simp only [e, meet_map, ← inter_assoc]
  have P := isSec_aug (tube_meet h₀ h s) fun i : q => h i
  exact fun c hc => P.exact (P.cx ⊤) (fun _ => le_rfl) (bEx_tube (tube_meet h₀ h s) (fun i : q => h i) hZ
    (fun x hx z => by simpa using hq ⟨hx.1, z⟩) (hr.imp_right (by omega))) hR ha c fun s l => ⟨⟨(hc s l).1, fun _ _ => trivial⟩, hc s l⟩

theorem _root_.ArtinSoluble.Z.K.CMTypeData.exactAt_affine {U₀ : Set (n → Af k)} {U : I → Set (n → Af k)} (hR : R = Witt p ∨ R = ⊤) (h₀ : X.IsTube U₀)
    (h : ∀ i, X.IsTube (U i)) (hc : ∃ s : Finset I, U₀ ⊆ ⋃ i ∈ s, U i) {a : ℂ_[p]} (ha : a ∈ R) (r : ℕ) :
    ExactAt (fun s => X.sec R (U₀ ∩ meet U s)) (fun s => {F | ∀ x ∈ X.core (U₀ ∩ meet U s), ‖F x‖ ≤ ‖a‖}) r :=
  exactAt_local (Z := ∅) hR h₀ h ⟨∅, isCompact_empty, isOpen_empty, by simp⟩ (by rwa [diff_empty]) ha (.inl rfl)

end ArtinSoluble.Z.K.TowerCechCohomology
