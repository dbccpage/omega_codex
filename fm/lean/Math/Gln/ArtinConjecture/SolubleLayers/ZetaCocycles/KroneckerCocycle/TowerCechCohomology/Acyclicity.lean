import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.TubeDescent
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.FourierDecomposition
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.TowerCechCohomology
open CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n I : Type} [Fintype n]
  {U U' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L L' : Submodule ℤ (n × X.Φ → ℂ)}
  {g g' τ τ' : Set (n × X.Φ → ℂ)} {G : (n × X.Φ → ℂ) → ℂ} {B B' : Submodule (𝓞 k) (n → Af k)} {r : ℕ}
  {S : Smoothing k n} {W : I → Set (n → Af k)}

theorem isSec_unaugmented (h : ∀ i, X.IsTube (W i)) : IsSec X (meet W) fun R => unaugmented fun s => X.sec R (meet W s) :=
  ⟨meet_anti, fun | [] => .inl ⟨rfl, fun _ => rfl⟩ | i :: s => .inr ⟨meet_cons ▸ tube_meet (h i) h s, fun _ => rfl⟩⟩

theorem tube_cons (h : ∀ i, X.IsTube (W i)) (i s) : X.IsTube (meet W (i :: s)) := meet_cons ▸ tube_meet (h i) h s

theorem isCh_meet_list {g τ : I → Set (n × X.Φ → ℂ)} (h : ∀ i, IsLevelChart L (g i) (τ i) (W i)) :
    ∀ s : List I, r + 1 ≤ s.length → IsLevelChart L (meet g s) (meet τ s) (meet W s)
  | i :: s, _ => by simpa only [meet_cons] using (h i).meet h s

omit [Fintype n] in
theorem stable_meet (hs : ∀ i, S.Stable (W i)) (s) : S.Stable (meet W s) := fun x hx t ht i hi => hs i x (hx i hi) t ht

variable (X S W R) in
def spectralCechComplex : List I → Set ((n → Af k) → ℂ_[p]) := unaugmented fun s => {F | F ∈ X.sec R (meet W s) ∧ X.HasSpec S (meet W s) F}

theorem mem_spectralCechComplex : ∀ {s}, F ∈ spectralCechComplex X R S W s ↔ F ∈ unaugmented (fun s => X.sec R (meet W s)) s ∧ X.HasSpec S (meet W s) F
  | [] => iff_self_and.2 (by rintro rfl; simp [HasSpec])
  | _ :: _ => .rfl

theorem isComplex_spectralCechComplex (h : ∀ i, X.IsTube (W i)) : Cx (spectralCechComplex X R S W) := by
  have c := (isSec_unaugmented h).cx R
  constructor <;> simp only [subset_def, mem_spectralCechComplex]
  · exact fun s => ⟨c.zero s, by simp [HasSpec]⟩
  · exact fun s _ a _ b => ⟨c.sub s _ a.1 _ b.1, fun ν h x hx => by simp [mul_sub, a.2 ν h x hx, b.2 ν h x hx]⟩
  · exact fun le _ a => ⟨c.mono le a.1, fun ν h x hx => a.2 ν h x ⟨meet_anti le hx.1, hx.2⟩⟩

variable (hS : S.Good X) (h : ∀ i, X.IsTube (W i)) (hs : ∀ i, S.Stable (W i))
include hS h hs

theorem exists_primitive [Finite I] (ne : ∀ i, (W i).Nonempty) (cov : ∀ x, ∃ i, x ∈ W i) {a : ℂ} (a0 : X.ι a ≠ 0) (a1 : ‖X.ι a‖ ≤ ‖X.ι 1‖)
    {c : List I → (n → Af k) → ℂ_[p]} (hc : ∀ s, s.length = r + 1 → c s ∈ X.sec ⊤ (meet W s) ∧ X.HasSpec S (meet W s) (c s))
    (b : ∀ s, s.length = r + 1 → c s ∈ sm (X.ι 1) (X.core (meet W s))) (z : ∀ s, s.length = r + 1 + 1 → cob c s ∈ sm (X.ι a) (X.core (meet W s))) :
    ∃ u : List I → (n → Af k) → ℂ_[p], (∀ s, s.length + 1 = r + 1 → u s ∈ unaugmented (fun s => X.sec ⊤ (meet W s)) s ∧ u s ∈ sm (X.ι 1) (X.core (meet W s))) ∧
      ∀ s, s.length = r + 1 → c s - cob u s ∈ sm (X.ι a) (X.core (meet W s)) := by
  obtain ⟨q, q0, qT, mean⟩ := exists_mean hS
  replace q0 : (q.card : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 q0.card_ne_zero
  obtain ⟨L₀, g, τ, hL, ch₀⟩ := exists_common h
  obtain ⟨L', B, G, l', -, le, hG⟩ := exists_cochain hL (fun s l => isCh_meet_list ch₀ s l.ge) (fun s l => (hc s l).1) (mul_ne_zero q0 a0) univ_mem
  have near (s : List I) (l) : c s - X.padicAvatar₂ (G s) ∈ sm (X.ι a) (X.core (meet W s)) := fun x hx => ((hG s l).2 x hx).trans (by
    rw [← nsmul_eq_mul]; exact IsUltrametricDist.norm_nsmul_le _ _)
  obtain ⟨b', z'⟩ := near_cochain (V := meet W) meet_anti a1 near b z
  obtain ⟨L, l⟩ := exists_lev X (B := B ⊔ transM S) (by rw [Submodule.coe_sup]; exact l'.compact.add (TowerAvatar.compact_trans hS))
    (Submodule.isOpen_mono le_sup_left l'.isOpen)
  choose d dg ch₁ using fun i => have c := (ch₀ i).down l'.level le
    c.up l (l'.le l le_sup_left) fun x hx => (Submodule.forall_mem_sup _ _).2 fun b hb t ht => add_assoc x b t ▸ hs i _ (c.add_mem l' x hx b hb) t ht
  have ch := isCh_meet_list (r := r) ch₁
  obtain ⟨J, _, y, χ, hχ, triv, inj, dec⟩ := exists_dec l l' le_sup_left
  choose! H hH sum using fun (s : List I) (e : s.length = r + 1) => dec _ (G s) (ch s e.ge).isAff ((hG s e).1.subset fun z hz i hi => dg i (hz i hi))
  obtain ⟨F, v⟩ : ∃ F : J → List I → (n → Af k) → ℂ_[p], ∀ j s, s.length = r + 1 → IsAvatarOn (meet W s) (F j s) (H s j) :=
    ⟨fun j s => X.padicAvatar₂ (H s j), fun j s e => (ch s e.ge).isAvatarOn_avatar_of_mem_bundle (hH s e j)⟩
  have eig (j : J) (s : List I) (e : s.length = r + 1) : ∀ x ∈ meet W s, ∀ t ∈ S.trans, F j s (x + t) = X.ι (chr (y j) t) * F j s x := fun x hx t ht =>
    (ch s e.ge).eigen l (hχ j) (hH s e j) (v j s e) x hx t (Submodule.mem_sup_right ht)
  replace sum (s : List I) (e : s.length = r + 1) : ∀ x ∈ meet W s, ∑ j, F j s x = X.padicAvatar₂ (G s) x := by
    have w := (isCh_meet_list ch₀ s e.ge).av l'.level.tors (hG s e).1
    exact of_rat X (ch s e.ge).isTube.isClopen.2 ((continuousOn_finset_sum .univ fun j _ => (v j s e).1.continuousOn).prodMk w.1.continuousOn)
      isClosed_diagonal fun x hx => by simp only [mem_diagonal_iff, w.2 x hx, (v _ s e).2 x hx, ← map_sum, sum s e _ ((ch s e.ge).gen hx)]
  have orth (s : List I) (e : r + 1 ≤ s.length) (E : J → (n → Af k) → ℂ_[p]) (lim : ∀ j, X.IsLimit (meet W s) (E j))
      (eig : ∀ j, ∀ x ∈ meet W s, ∀ t ∈ S.trans, E j (x + t) = X.ι (chr (y j) t) * E j x) (a : ℂ_[p])
      (b : ∀ x ∈ X.core (meet W s), ‖∑ j, E j x‖ ≤ ‖a‖) (j : J) : E j ∈ sm a (X.core (meet W s)) := fun x hx => by
    have t := (ch s e).isTube
    refine t.norm_eigen_le hS (stable_meet hs s) (y := y) (fun i j e => inj i j ((Submodule.forall_mem_sup _ _).2 fun b hb t ht => ?_)) lim eig (fun x hx => ?_) j x hx.1
    · simp only [AddChar.map_add_eq_mul, triv _ b hb, one_mul]; exact e t ht
    · simpa using mem_sm_of_mem_sm_core t (lim_sum t .univ lim) (a := a) (fun x hx => by simpa using b x hx) x hx
  suffices ∀ j, ∃ u : List I → (n → Af k) → ℂ_[p], (∀ s, s.length + 1 = r + 1 → u s ∈ ((isSec_unaugmented h).cx ⊤).grp s ∧ u s ∈ sm (X.ι 1) (X.core (meet W s))) ∧
      ∀ s, s.length = r + 1 → F j s - cob u s ∈ sm (X.ι a) (X.core (meet W s)) by
    choose u h1 h2 using this
    refine ⟨fun s => ∑ j, u j s, fun s e => ⟨(((isSec_unaugmented h).cx ⊤).grp s).sum_mem fun j _ => (h1 j s e).1, sum_mem fun j _ => (h1 j s e).2⟩, fun s e x hx => ?_⟩
    simpa [cob_sum, sum s e x hx.1] using add_mem (near s e) (sum_mem (t := .univ) fun j _ => h2 j s e) x hx
  intro j
  by_cases! one : ∀ t ∈ S.trans, chr (y j) t = 1
  · refine ⟨fun _ => 0, fun _ _ => ⟨zero_mem _, zero_mem _⟩, fun s e x hx => ?_⟩
    have neg {t} (ht : t ∈ q) : -t ∈ S.trans := (transM S).neg_mem (qT ht)
    have := orth s e.ge (fun j x => X.ι (∑ t ∈ q, chr (y j) (-t)) * F j s x) (fun j => (lim_const (ch s e.ge).isTube _).mul (v j s e).1)
      (fun j x hx t ht => by rw [eig j s e x hx t ht, mul_left_comm]) (q.card * X.ι a) (fun x hx => by
        simp only [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← norm_neg, ← zero_sub, ← mean _ _ (hc s e).2 x hx, ← Finset.sum_sub_distrib]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun t ht => ?_
        have m := stable_meet hs s x hx.1 _ (neg ht)
        simp only [← eig _ s e x hx.1 _ (neg ht), sum s e _ m, sub_eq_add_neg x]
        exact (hG s e).2 _ ⟨m, fun i w hw => (congrArg₂ (· + ·) (hx.2 i w hw) ((neg ht).1 i w (by
          rintro rfl; obtain ⟨σ, a, b⟩ := hw.2; exact hS.mult σ a b))).trans (add_zero 0)⟩) j x hx
    rw [Finset.sum_congr rfl fun t ht => one _ (neg ht)] at this
    exact le_of_mul_le_mul_left (by simpa using this) (norm_pos_iff.2 q0)
  have nt : ∀ b ∉ S.w.asIdeal, ∃ x h, χ j ⟨_, l.level.smul b x h⟩ ≠ 1 := fun b hb => by
    obtain ⟨t, ht, one⟩ := one
    obtain ⟨u, hu, m⟩ := exists_inv l'.isOpen ht hb
    obtain ⟨x, hx : X.co x - u ∈ B⟩ := (dense X).exists_mem_open (l'.isOpen.preimage (continuous_sub_right u)) ⟨u, by simp⟩
    refine ⟨x, (l.mem x).2 (Submodule.mem_sup.2 ⟨_, hx, u, hu, sub_add_cancel _ _⟩), ?_⟩
    rwa [hχ, Ad.co_smul, ← sub_add_cancel (b • X.co x) t, AddChar.map_add_eq_mul,
      triv j _ (by simpa only [smul_sub, sub_sub_sub_cancel_right] using B.sub_mem (B.smul_mem b hx) m), one_mul]
  refine step (V := meet W) (S := unaugmented fun s => X.sec ⊤ (meet W s)) meet_anti ch (X.exactAt_bundle l.level d (fun i => (ch₁ i).nonempty (ne i))
    (fun z => (cov (X.co z)).imp fun i => ((ch₁ i).mem z).1) hS.mult nt a (r + 1)) ?_ (F j) ?_ fun s e => ?_
  · rintro (_ | ⟨i, s⟩) G m
    · obtain rfl := m; exact ⟨0, ⟨rfl, zero_mem _⟩, fun _ t _ => isAvatarOn_zero t⟩
    have c := isCh_meet_list ch₁ (i :: s) le_rfl
    have v := c.isAvatarOn_avatar_of_mem_bundle m.1
    exact ⟨_, ⟨v.sec, (c.mem_small_iff_of_isAvatarOn v 1).2 m.2⟩, fun _ _ => v.mono⟩
  · intro s e
    have := ((ch s e.ge).mem_small_iff_of_isAvatarOn (v j s e) 1).1 (orth s e.ge (F · s) (fun j => (v j s e).1) (eig · s e) _ (fun x hx => sum s e x hx.1 ▸ b' s e x hx) j)
    obtain ⟨i, s, rfl⟩ := List.exists_cons_of_length_eq_add_one e
    exact ⟨H _ j, ⟨hH _ e j, this⟩, v j _ e⟩
  refine orth s (by omega) (fun j => cob (F j) s) (fun j => (isAvatarOn_coboundary (G := (H · j)) (ch s (by omega)).isTube fun t sub k =>
    (v j t (by omega)).mono (meet_anti sub)).1) (fun j x hx t ht => ?_) _ (fun x hx => le_trans (congrArg _ ?_).le (z' s e x hx)) j
  · rw [cob_apply, cob_apply, ← cob_mul]; exact cob_congr fun u sub k => eig j u (by omega) x (meet_anti sub hx) t ht
  · simp only [cob_apply]; rw [← cob_sum]; exact cob_congr fun u sub k => sum u (by omega) x (meet_anti sub hx.1)

theorem project {I' : Type} (f : List I' → List I) (hf : ∀ {s t}, s ⊆ t → f s ⊆ f t) {c u : List I' → (n → Af k) → ℂ_[p]} {a : ℂ_[p]}
    (hR : R = Witt p ∨ R = ⊤) (hc : ∀ s, s.length = r → c s ∈ spectralCechComplex X R S W (f s))
    (hu : ∀ s, s.length + 1 = r → u s ∈ unaugmented (fun s => X.sec R (meet W s)) (f s)) (z : ∀ s, s.length = r → c s - cob u s ∈ sm a (X.core (meet W (f s)))) :
    ∃ v : List I' → (n → Af k) → ℂ_[p], (∀ s, s.length + 1 = r → v s ∈ spectralCechComplex X R S W (f s) ∧
      ∀ b, u s ∈ sm b (X.core (meet W (f s))) → v s ∈ sm b (X.core (meet W (f s)))) ∧ ∀ s, s.length = r → c s - cob v s ∈ sm a (X.core (meet W (f s))) := by
  obtain ⟨e, he⟩ := exists_projector hS
  have key : ∀ s, ∀ F ∈ unaugmented (fun s => X.sec R (meet W s)) s, (e F ∈ spectralCechComplex X R S W s ∧ ∀ b, F ∈ sm b (X.core (meet W s)) → e F ∈ sm b (X.core (meet W s))) ∧
      (X.HasSpec S (meet W s) F → EqOn (e F) F (X.core (meet W s))) := by
    rintro (_ | ⟨i, s⟩) F m
    · obtain rfl := m; rw [map_zero]; exact ⟨⟨rfl, fun _ => id⟩, fun _ _ _ => rfl⟩
    obtain ⟨a, b, c, d⟩ := he _ (tube_cons h i s) (stable_meet hs _) R hR F m
    exact ⟨⟨⟨a, b⟩, fun _ => d _⟩, c⟩
  refine ⟨fun s => e (u s), fun s l => (key _ _ (hu s l)).1, fun s l x hx => ?_⟩
  have C := (isSec_unaugmented h).cx R
  have m := mem_spectralCechComplex.1 (hc s l)
  have := (key _ _ (C.sub _ _ m.1 (cob u s) (cob_mem (S := C.grp (f s)) fun t sub k => C.mono (hf sub) (hu t (k.trans l))))).1.2 a (z s l) x hx
  rwa [map_sub, map_cob, Pi.sub_apply, (key _ _ m.1).2 m.2 hx] at this

theorem exactAt_finite [Finite I] (ne : ∀ i, (W i).Nonempty) (cov : ∀ x, ∃ i, x ∈ W i) (hR : R = Witt p ∨ R = ⊤) {a} (ha : a ∈ R) (r) :
    ExactAt (spectralCechComplex X R S W) (fun s => {F | ∀ x ∈ X.core (meet W s), ‖F x‖ ≤ ‖a‖}) r := fun c hc z => by
  suffices ex : ∀ a ≠ 0, BEx r (spectralCechComplex X ⊤ S W) (spectralCechComplex X ⊤ S W) (fun s => X.core (meet W s)) a by
    obtain ⟨u, h1, h2⟩ := (isSec_unaugmented h).exact (isComplex_spectralCechComplex h) (fun _ _ m => (mem_spectralCechComplex.1 m).1) ex hR ha c (fun s l => ⟨by
      have m := hc s l; cases s; exacts [m, ⟨⟨m.1.1, fun _ _ => trivial⟩, m.2⟩], (mem_spectralCechComplex.1 (hc s l)).1⟩) z
    exact (project hS h hs id id hR hc h1 h2).imp fun v h => ⟨fun s l => (h.1 s l).1, h.2⟩
  clear hc z
  refine bEx_of_one X ?_ (isComplex_spectralCechComplex h).zero fun a a0 a1 c hc b z => ?_
  · rintro (_ | ⟨i, s⟩) a F m
    · obtain rfl := m; exact smul_zero a
    exact ⟨sec_smul (tube_cons h i s) (Subring.mem_top a) m.1, fun ν h x hx => by simp [mul_left_comm _ a, ← Finset.mul_sum, m.2 ν h x hx]⟩
  rcases r with _ | r
  · exact ⟨fun _ => 0, by simp, fun .nil l => by simp [show c [] = 0 from hc [] l]⟩
  obtain ⟨u, h1, h2⟩ := exists_primitive hS h hs ne cov a0 a1 (c := c) (r := r) (fun (i :: s) l => hc _ l) b z
  exact (project hS h hs id id (.inr rfl) hc (fun s l => (h1 s l).1) h2).imp fun v h => ⟨fun s l => ⟨(h.1 s l).1, (h.1 s l).2 _ (h1 s l).2⟩, h.2⟩

theorem exactAt_spectralCechComplex (hc : ∃ s : Finset I, ⋃ i ∈ s, W i = univ) (hR : R = Witt p ∨ R = ⊤) {a} (ha : a ∈ R) (r) :
    ExactAt (spectralCechComplex X R S W) (fun s => {F | ∀ x ∈ X.core (meet W s), ‖F x‖ ≤ ‖a‖}) r := by
  obtain ⟨I', _, f, ne, cov⟩ : ∃ (I' : Type) (_ : Fintype I') (f : I' → I), (∀ i, (W (f i)).Nonempty) ∧ ∀ x, ∃ i, x ∈ W (f i) := by
    obtain ⟨q, hq⟩ := hc
    exact ⟨{i : q // (W i).Nonempty}, .ofFinite _, (·.1), (·.2), fun x => let ⟨i, hi, m⟩ := mem_iUnion₂.1 (hq.ge (mem_univ x)); ⟨⟨⟨i, hi⟩, x, m⟩, m⟩⟩
  refine exactAt_of_sub (isComplex_spectralCechComplex h) (cx_setOf_norm_le (fun le => inter_subset_inter_left _ (meet_anti le)) a) f ?_
  rintro (_ | ⟨i, s⟩) j -
  · have e (t : List I') : spectralCechComplex X R S W (t.map f) = spectralCechComplex X R S (fun i => W (f i)) t := by simp only [spectralCechComplex, ← meet_map f]; cases t <;> rfl
    simp only [List.nil_append, e, meet_map]
    exact exactAt_finite hS (fun i => h (f i)) (fun i => hs (f i)) ne cov hR ha j
  have ex := exactAt_affine hR (tube_cons h i s) (fun i => h (f i)) ⟨.univ, fun x _ => by simpa using cov x⟩ ha j
  have e (t : List I) : meet W (i :: s) ∩ meet W t = meet W (i :: s ++ t) := Set.ext fun _ => List.forall_mem_append.symm
  simp only [← meet_map f, e] at ex
  intro c hc z
  obtain ⟨u, h1, h2⟩ := ex c (fun t l => (hc t l).1) z
  exact (project hS h hs (fun t => i :: s ++ t.map f) (fun le => List.append_subset.2 ⟨List.subset_append_left _ _,
    List.subset_append_of_subset_right _ (List.map_subset f le)⟩) hR hc h1 h2).imp fun v h => ⟨fun s l => (h.1 s l).1, h.2⟩

end ArtinSoluble.Z.K.TowerCechCohomology
