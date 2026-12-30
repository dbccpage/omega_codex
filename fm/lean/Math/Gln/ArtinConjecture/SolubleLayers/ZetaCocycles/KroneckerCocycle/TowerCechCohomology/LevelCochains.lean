import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.BoundedComplexes
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.TowerCechCohomology
open CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n I : Type} [Fintype n]
  {U U' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L L' : Submodule ℤ (n × X.Φ → ℂ)}
  {g g' τ τ' : Set (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {B B' : Submodule (𝓞 k) (n → Af k)} {r : ℕ}

variable (X) in
omit [Fintype n] in
theorem dense : DenseRange (X.co (n := n)) := DenseRange.piMap fun _ =>
  (X.b⁻¹.mulLeft.surjective.denseRange).comp denseRange_algebraMap (continuous_const_mul _)

variable (X) in
omit [Fintype n] in
theorem of_rat {Y : Type} [TopologicalSpace Y] {f : (n → Af k) → Y} {C : Set Y} (o : IsOpen U) (hf : ContinuousOn f U) (hC : IsClosed C)
    (h : ∀ x, X.co x ∈ U → f (X.co x) ∈ C) : ∀ x ∈ U, f x ∈ C := fun x hx => by_contra fun e =>
  let ⟨y, hy⟩ := (dense X).exists_mem_open (hf.isOpen_inter_preimage o hC.isOpen_compl) ⟨x, hx, e⟩; hy.2 (h y hy.1)

variable (L B) in
structure Lev : Prop where
  compact : IsCompact (B : Set (n → Af k))
  isOpen : IsOpen (B : Set (n → Af k))
  level : X.IsLevel L
  mem : ∀ x, emb X.Φ x ∈ L ↔ X.co x ∈ B
  conn : ∀ x, X.IsConn L x ↔ ∃ z ∈ B, X.co x - z ∈ zeroAt X.connᶜ

variable (X) in
theorem exists_lev (c : IsCompact (B : Set (n → Af k))) (o : IsOpen (B : Set (n → Af k))) : ∃ L, Lev (X := X) L B :=
  (X.exists_level B c o).imp fun _ h => ⟨c, o, h.1, h.2.1, h.2.2⟩

theorem Lev.rat (h : Lev L B) {a} (ha : a ∈ L) : ∃ x, X.co x ∈ B ∧ emb X.Φ x = a :=
  (h.level.tors.le (mem_tors ha)).imp fun x (e : emb X.Φ x = _) => ⟨(h.mem x).1 (e ▸ ha), e⟩

theorem exists_fine {N : Set (n → Af k)} (hN : N ∈ 𝓝 0) {ι : Type} [Finite ι] (f : ι → Submodule ℤ (n × X.Φ → ℂ))
    (hf : ∀ i, tors (f i) = X.M n) : ∃ L B, Lev L B ∧ ↑B ⊆ N ∧ ∀ i, L ≤ f i := by
  obtain ⟨N', h1, h2⟩ := iInter_mem.2 fun i => X.lat_mem_nhds (hf i)
  obtain ⟨m, m0, hm⟩ := (hasBasis_box 0).mem_iff.1 (inter_mem hN h1)
  have e (y : n → Af k) : y ∈ box univ 0 (m : k) ↔ ∀ i (w : Pl k), Valued.v (y i w) ≤ w.valuation k m :=
    forall₂_congr fun i w => by rw [show (0 : n → Af k) i w = 0 from rfl, sub_zero]; exact true_imp_iff
  let B : Submodule (𝓞 k) (n → Af k) := ⟨⟨⟨box univ 0 (m : k), fun a b => (e _).2 fun i w => Valued.v.map_add_le ((e _).1 a i w) ((e _).1 b i w)⟩,
    by simp [box]⟩, fun a y h => (e _).2 fun i w => by
      rw [Pi.smul_apply, Algebra.smul_def]
      exact (Valued.v.map_mul _ (y i w)).trans_le ((mul_le_of_le_one_left' (w.coe_mem_adicCompletionIntegers (K := k) a)).trans ((e _).1 h i w))⟩
  obtain ⟨L, h⟩ := exists_lev X (B := B) (isCompact_box _ _) (isClopen_box _ _ (Nat.cast_ne_zero.2 m0)).2
  refine ⟨L, B, h, fun _ h => (hm h).1, fun i a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.rat ha
  exact mem_iInter.1 (h2 (hm hx).2) i

def IsLevelChart (L : Submodule ℤ (n × X.Φ → ℂ)) (g τ : Set (n × X.Φ → ℂ)) (U : Set (n → Af k)) : Prop :=
  tors L = X.M n ∧ ∃ c : Chart X.ι L, c.gen = g ∧ c.tube = τ ∧ X.tube c = U

theorem exists_isLevelChart : X.IsTube U → ∃ L g τ, IsLevelChart (X := X) L g τ U | ⟨L, h, c, e⟩ => ⟨L, _, _, h, c, rfl, rfl, e.symm⟩
theorem IsLevelChart.isTube : IsLevelChart L g τ U → X.IsTube U | ⟨h, c, _, _, e⟩ => ⟨L, h, c, e.symm⟩
theorem IsLevelChart.isAff : IsLevelChart L g τ U → IsAff L g | ⟨_, c, e, _⟩ => e ▸ c.isAff
theorem IsLevelChart.mem (h : IsLevelChart L g τ U) (x) : X.co x ∈ U ↔ emb X.Φ x ∈ τ := by
  obtain ⟨h, c, -, rfl, rfl⟩ := h; exact co_mem_tube h c x
theorem IsLevelChart.rat (h : IsLevelChart L g τ U) {z} (hz : z ∈ τ) : ∃ x, X.co x ∈ U ∧ emb X.Φ x = z := by
  obtain ⟨c, -, rfl, -⟩ := h.2; exact (h.1.le hz.1).imp fun x (e : emb X.Φ x = _) => ⟨(h.mem x).2 (e ▸ hz), e⟩
theorem IsLevelChart.nonempty (h : IsLevelChart L g τ U) (hU : U.Nonempty) : τ.Nonempty :=
  let ⟨x, hx⟩ := (dense X).exists_mem_open h.isTube.isClopen.2 hU; ⟨_, (h.mem x).1 hx⟩
theorem IsLevelChart.down (h : IsLevelChart L g τ U) (l : X.IsLevel L') (le : L' ≤ L) : IsLevelChart L' g τ U := by
  obtain ⟨h, c, rfl, rfl, rfl⟩ := h
  have := c.tube_down l.lat le (l.tors.trans h.symm)
  exact ⟨l.tors, c.down l.lat le, rfl, this, by simp only [CMTypeData.tube, this]⟩

theorem IsLevelChart.inter (h : IsLevelChart L g τ U) (h' : IsLevelChart L g' τ' U') : IsLevelChart L (g ∩ g') (τ ∩ τ') (U ∩ U') := by
  have a := (h.isTube.inter h'.isTube).isClopen
  obtain ⟨h, c, rfl, rfl, rfl⟩ := h
  obtain ⟨-, d, rfl, rfl, rfl⟩ := h'
  have b := IsTube.isClopen ⟨L, h, c.mul d, rfl⟩
  have e (x : n → k) : X.co x ∈ X.tube (c.mul d) ↔ X.co x ∈ X.tube c ∩ X.tube d := by simp only [mem_inter_iff, co_mem_tube h, Chart.tube_mul]
  exact ⟨h, c.mul d, c.gen_mul d, c.tube_mul d, Subset.antisymm (of_rat X b.2 continuousOn_id a.1 fun x => (e x).1)
    (of_rat X a.2 continuousOn_id b.1 fun x => (e x).2)⟩

theorem IsLevelChart.meet (h : IsLevelChart L g τ U) {g' τ' : I → Set (n × X.Φ → ℂ)} {U' : I → Set (n → Af k)} (h' : ∀ i, IsLevelChart L (g' i) (τ' i) (U' i))
    (s : List I) : IsLevelChart L (g ∩ meet g' s) (τ ∩ meet τ' s) (U ∩ meet U' s) := by
  induction s generalizing g τ U with
  | nil => simpa
  | cons i s ih => simpa only [meet_cons, inter_assoc] using ih (h.inter (h' i))

theorem exists_common [Finite I] {U : I → Set (n → Af k)} (h : ∀ i, X.IsTube (U i)) :
    ∃ (L : _) (g τ : I → Set (n × X.Φ → ℂ)), tors L = X.M n ∧ ∀ i, IsLevelChart L (g i) (τ i) (U i) := by
  choose f g τ h using fun i => exists_isLevelChart (h i)
  obtain ⟨L, B, l, -, le⟩ := exists_fine univ_mem f fun i => (h i).1
  exact ⟨L, g, τ, l.level.tors, fun i => (h i).down l.level (le i)⟩

theorem lim_mono (h : X.IsLimit U F) (le : U' ⊆ U) : X.IsLimit U' F := fun ε e =>
  let ⟨L, a, c, G, b, d, f⟩ := h ε e; ⟨L, a, c, G, b, le.trans d, fun x hx => f x (le hx)⟩

theorem lim_const (h : X.IsTube U) (a : ℂ) : X.IsLimit U fun _ => X.ι a := fun ε e => by
  obtain ⟨L, h, c, rfl⟩ := h
  refine ⟨L, h, c, _, c.isAff.isReg_const a, le_rfl, fun x _ => ?_⟩
  have : ((𝓝 x).comap X.co).NeBot := comap_neBot fun _ h => (dense X).mem_nhds h
  simp [CMTypeData.extend, tendsto_const_nhds.limUnder_eq, e.le]

theorem lim_sum (h : X.IsTube U) (s : Finset I) {F : I → (n → Af k) → ℂ_[p]} (hF : ∀ i, X.IsLimit U (F i)) : X.IsLimit U (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (by have := lim_const h 0; rwa [map_zero] at this) fun i _ => hF i

omit [Fintype n] in
theorem etale_subset : U ∩ zeroAt X.conn ⊆ X.core U := fun _ h => ⟨h.1, fun i w hw => h.2 i w hw.1⟩

theorem mem_sm_of_mem_sm_core (h : X.IsTube U) (hF : X.IsLimit U F) {a} (b : F ∈ sm a (X.core U)) : F ∈ sm a U := fun x hx =>
  h.norm_le ⟨x, hx⟩ hF inter_subset_left (fun y hy => b y (etale_subset hy)) x hx

variable (U G F) in
structure IsAvatarOn : Prop where
  lim : X.IsLimit U F
  eq : ∀ x, X.co x ∈ U → F (X.co x) = X.ι (G (emb X.Φ x))

theorem IsAvatarOn.mono (h : IsAvatarOn U F G) (le : U' ⊆ U) : IsAvatarOn U' F G := ⟨lim_mono h.1 le, fun x hx => h.2 x (le hx)⟩
theorem IsAvatarOn.sec (h : IsAvatarOn U F G) : F ∈ X.sec ⊤ U := ⟨lim_mono h.1 inter_subset_left, fun _ _ => trivial⟩
theorem isAvatarOn_zero (h : X.IsTube U) : IsAvatarOn (X := X) U 0 0 := ⟨by have := lim_const h 0; rwa [map_zero] at this, by simp⟩

theorem isAvatarOn_coboundary (h : X.IsTube U) {F : List I → (n → Af k) → ℂ_[p]} {G : List I → (n × X.Φ → ℂ) → ℂ} {s : List I}
    (e : ∀ t, t ⊆ s → t.length + 1 = s.length → IsAvatarOn U (F t) (G t)) : IsAvatarOn U (cob F s) (cob G s) := by
  let S : AddSubgroup (((n → Af k) → ℂ_[p]) × ((n × X.Φ → ℂ) → ℂ)) :=
    ⟨⟨⟨{x | IsAvatarOn U x.1 x.2}, fun a b => ⟨a.1.add b.1, fun x hx => by simp [a.2 x hx, b.2 x hx]⟩⟩, isAvatarOn_zero h⟩,
      fun a => ⟨(congrArg (X.IsLimit U) (funext fun x => by simp)).mp ((lim_const h (-1)).mul a.1), fun x hx => by simp [a.2 x hx]⟩⟩
  have : IsAvatarOn U (AddMonoidHom.fst _ _ _) (AddMonoidHom.snd _ _ _) := cob_mem (S := S) (c := fun t => (F t, G t)) e
  rwa [map_cob, map_cob] at this

theorem IsLevelChart.av (h : IsLevelChart L g τ U) (e : tors L' = X.M n) (hG : IsReg L' g G) : IsAvatarOn U (X.padicAvatar₂ G) G := by
  obtain ⟨h, c, rfl, -, rfl⟩ := h
  exact ⟨isLimit_tube_avatar h c (hG.mem_natAlg e), fun x hx => avatar_co_eq_of_isReg h c e hG ((co_mem_tube h c x).1 hx)⟩

theorem IsLevelChart.mem_small_iff_of_isAvatarOn (h : IsLevelChart L g τ U) (v : IsAvatarOn U F G) (a : ℂ) : F ∈ sm (X.ι a) (X.core U) ↔ G ∈ X.small a τ := by
  refine ⟨fun b z hz => ?_, fun b x hx => of_rat X h.isTube.isClopen.2 v.1.continuousOn.norm isClosed_Iic
    (fun x hx => v.2 x hx ▸ b _ ((h.mem x).1 hx)) x hx.1⟩
  obtain ⟨x, hx, rfl⟩ := h.rat hz
  exact v.2 x hx ▸ mem_sm_of_mem_sm_core h.isTube v.1 b _ hx

theorem IsLevelChart.isAvatarOn_avatar_of_mem_bundle (h : IsLevelChart L g τ U) {y : AddChar L ℂ} (hG : G ∈ bundle y g) : IsAvatarOn U (X.padicAvatar₂ G) G := by
  obtain ⟨L', le, hG⟩ := hG.1
  refine h.av (((tors_mono le).antisymm fun x ⟨m, m0, hm⟩ => ?_).trans h.1) hG
  have rk {L : Submodule ℤ (n × X.Φ → ℂ)} (h : IsLat L) := @ZLattice.rank ℝ _ _ _ _ _ _ _ _ _ _ L h.1 (@IsZLattice.mk _ _ _ _ _ _ h.1 h.2)
  have l := h.isAff.choose_spec.1.lat
  have : Module.Finite ℤ L := .of_fg l.fg
  have := (L'.comap L.subtype).finiteQuotientOfFreeOfRankEq ((Submodule.comapSubtypeEquivOfLe le).finrank_eq.trans ((rk hG.choose_spec.1.lat).trans (rk l).symm))
  exact ⟨Nat.card (L ⧸ L'.comap L.subtype) * m, mul_ne_zero Nat.card_pos.ne' m0, by
    rw [mul_smul]; exact (L'.comap L.subtype).toAddSubgroup.nsmul_index_mem ⟨_, hm⟩⟩

variable {V : List I → Set (n → Af k)} {S S' : List I → Set ((n → Af k) → ℂ_[p])} {c : List I → (n → Af k) → ℂ_[p]}

theorem exists_cochain [Finite I] {g τ : List I → Set (n × X.Φ → ℂ)} (hL : tors L = X.M n) (h : ∀ s, s.length = r → IsLevelChart L (g s) (τ s) (V s))
    (hc : ∀ s, s.length = r → c s ∈ X.sec ⊤ (V s)) {a : ℂ_[p]} (a0 : a ≠ 0) {N : Set (n → Af k)} (hN : N ∈ 𝓝 0) :
    ∃ L' B, ∃ G : List I → (n × X.Φ → ℂ) → ℂ, Lev L' B ∧ ↑B ⊆ N ∧ L' ≤ L ∧ ∀ s, s.length = r → IsReg L' (g s) (G s) ∧
      c s - X.padicAvatar₂ (G s) ∈ sm a (X.core (V s)) := by
  have (s : List I) (l : s.length = r) : ∃ L', tors L' = X.M n ∧ ∃ G, IsReg L' (g s) G ∧ c s - X.padicAvatar₂ G ∈ sm a (X.core (V s)) := by
    obtain ⟨d, e, -, e'⟩ := (h s l).2
    rw [← e, ← e']; exact exists_approx hL d (e' ▸ hc s l) (norm_pos_iff.2 a0)
  choose! f hf G hG using this
  obtain ⟨L', B, l, sub, le⟩ := exists_fine hN (fun s : Option (List.Vector I r) => s.elim L (f ·.1)) (Option.rec hL fun s => hf s.1 s.2)
  exact ⟨L', B, G, l, sub, le none, fun s e => (hG s e).imp_left fun h => h.mono l.level.lat (le (some ⟨s, e⟩))⟩

omit [Fintype n] in
theorem near_cochain (hV : ∀ {s t}, s ⊆ t → V t ⊆ V s) {a : ℂ_[p]} (a1 : ‖a‖ ≤ ‖X.ι 1‖) {F : List I → (n → Af k) → ℂ_[p]}
    (e : ∀ s, s.length = r → c s - F s ∈ sm a (X.core (V s))) (b : ∀ s, s.length = r → c s ∈ sm (X.ι 1) (X.core (V s)))
    (z : ∀ s, s.length = r + 1 → cob c s ∈ sm a (X.core (V s))) :
    (∀ s, s.length = r → F s ∈ sm (X.ι 1) (X.core (V s))) ∧ ∀ s, s.length = r + 1 → cob F s ∈ sm a (X.core (V s)) := by
  refine ⟨fun s l => ?_, fun s l => ?_⟩
  · rw [← sub_sub_cancel (c s) (F s)]; exact sub_mem (b s l) fun x hx => (e s l x hx).trans a1
  · rw [← sub_sub_cancel (cob c s) (cob F s), ← cob_sub]
    exact sub_mem (z s l) (cob_mem fun t sub k x hx => e t (by omega) x ⟨hV sub hx.1, hx.2⟩)

variable (X) in
omit [Fintype n] in
theorem bEx_of_one (hS : ∀ s (a : ℂ_[p]), ∀ F ∈ S s, a • F ∈ S s) (h0 : ∀ s, 0 ∈ S s)
    (h : ∀ a : ℂ, X.ι a ≠ 0 → ‖X.ι a‖ ≤ ‖X.ι 1‖ → ∀ c : List I → (n → Af k) → ℂ_[p], (∀ s, s.length = r → c s ∈ S s) →
      (∀ s, s.length = r → c s ∈ sm (X.ι 1) (V s)) → (∀ s, s.length = r + 1 → cob c s ∈ sm (X.ι a) (V s)) →
      ∃ u : List I → (n → Af k) → ℂ_[p], (∀ s, s.length + 1 = r → u s ∈ S s ∧ u s ∈ sm (X.ι 1) (V s)) ∧
        ∀ s, s.length = r → c s - cob u s ∈ sm (X.ι a) (V s)) (a : ℂ_[p]) (a0 : a ≠ 0) : BEx r S S V a := by
  intro b b0 c hc z
  rcases le_total ‖b‖ ‖a‖ with l | l
  · exact ⟨fun _ => 0, fun s _ => ⟨h0 s, zero_mem _⟩, fun s e x hx => by simpa using ((hc s e).2 x hx).trans l⟩
  have pos := norm_pos_iff.2 b0
  obtain ⟨q, hq⟩ : ∃ q : ℂ, ‖X.ι q‖ = ‖a / b‖ := ((UniformSpace.Completion.denseRange_coe.comp X.j.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)).exists_mem_open (IsUltrametricDist.isOpen_sphere (0 : ℂ_[p])
      (norm_ne_zero_iff.2 (div_ne_zero a0 b0))) ⟨a / b, mem_sphere_zero_iff_norm.2 rfl⟩).imp fun _ => mem_sphere_zero_iff_norm.1
  have e1 (F : (n → Af k) → ℂ_[p]) (V) : b • F ∈ sm b V ↔ F ∈ sm (X.ι 1) V := forall₂_congr fun x _ => by simp [pos]
  have e2 (F : (n → Af k) → ℂ_[p]) (V) : b • F ∈ sm a V ↔ F ∈ sm (X.ι q) V := forall₂_congr fun x _ => by simp [hq, le_div_iff₀' pos]
  obtain ⟨u, h1, h2⟩ := h q (norm_ne_zero_iff.1 (by simp [hq, a0, b0])) (by simpa [hq, div_le_one pos]) (fun s => b⁻¹ • c s)
    (fun s l => hS s _ _ (hc s l).1) (fun s l => by rw [← e1, smul_inv_smul₀ b0]; exact (hc s l).2)
    fun s l => by rw [← e2, cob_smul, smul_inv_smul₀ b0]; exact z s l
  exact ⟨fun s => b • u s, fun s l => (h1 s l).imp (hS s _ _) (e1 _ _).2,
    by simpa only [← e2, smul_sub, smul_inv_smul₀ b0, cob_smul] using h2⟩

end ArtinSoluble.Z.K.TowerCechCohomology
