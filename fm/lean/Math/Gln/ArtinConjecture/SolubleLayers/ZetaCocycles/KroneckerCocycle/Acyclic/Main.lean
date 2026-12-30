import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.GoodModels
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.BundleSections
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.MumfordArgument
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

theorem unaugmented_eq (t : Triv y L') (good : ∀ L' ≤ L, IsLat L' → Good v D L') (d : I → Ch v D L) :
    (unaugmented fun s => LineBundleSections₂ y {z | eqn (s.map d) z ≠ 0} ∩ {G | ∀ x ∈ D, v (eqn (s.map d) x) = 1 → v (G x) ≤ v 1}) =
      fun s => (Sec y (s.map d) : Set ((J → ℂ) → ℂ)) := by
  rw [map_one]
  ext (_ | ⟨i, s⟩) G
  · exact ⟨fun (h : _ = _) => h ▸ (Sec y _).zero_mem, fun h => h.1 rfl⟩
  · exact (mem_sec_iff t good (by simp)).symm

theorem exactAt_infinite (h : ¬ ∃ L', Triv y L') (d : I → Ch v D L) (a : ℂ) (r : ℕ) :
    ExactAt (unaugmented fun s => LineBundleSections₂ y {z | eqn (s.map d) z ≠ 0} ∩ {G | ∀ x ∈ D, v (eqn (s.map d) x) = 1 → v (G x) ≤ v 1})
      (fun s => {G | ∀ x ∈ D, v (eqn (s.map d) x) = 1 → v (G x) ≤ v a}) r := fun c cS _ => by
  refine ⟨fun _ => 0, fun s _ => ?_, fun s hs x _ e => ?_⟩ <;> rcases s with _ | ⟨i, s⟩
  · rfl
  · obtain ⟨θ, hθ, e⟩ := exists_theta (eqn_mem ((i :: s).map d)).1
    exact ⟨⟨⟨L, le_rfl, IsAff.isReg_const ⟨_, deg_pol (by simp), θ, hθ, by simp only [← e, Ne, Th.normalizedValue_eq_zero_iff]⟩ 0⟩, by simp⟩, by simp⟩
  · simp [show c [] = 0 from cS _ hs]
  · simp [not_not.1 (mt (exists_triv (cS _ hs).1 (v_ne e)) h)]

theorem exactAt_complex {U : I → Set (J → ℂ)} (h : ∀ i, IsAff L (U i)) (hc : ⋃ i, U i = univ) (hy : y ≠ 1) (r : ℕ) :
    ExactAt (unaugmented fun s => LineBundleSections₂ y (meet U s)) (fun s => {G | EqOn G 0 (meet U s)}) r := by
  obtain ⟨u, hu⟩ := IsAff.finite_subcover h
  have (i : I) : ∃ d : Ch 1 ⊤ L, U i = {z | d.f z ≠ 0} :=
    let ⟨H, pol, θ, hθ, e⟩ := h i; ⟨⟨H, _, pol, in_complex hθ⟩, by simpa only [Ne, Th.normalizedValue_eq_zero_iff] using e⟩
  choose d hd using this
  have e (s) : meet U s = {z | eqn (s.map d) z ≠ 0} := by simp only [meet, eqn_ne, List.forall_mem_map, hd, mem_setOf_eq]
  simp only [e]
  by_cases t : ∃ L', Triv y L'
  swap
  · simpa [EqOn, Valuation.one_apply_le_one] using exactAt_infinite t d 0 r
  obtain ⟨L', t⟩ := t
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hy
  have cov (z) : ∃ i : u, (d i).f z ≠ 0 := by simpa [hd] using (hu.trans hc).ge (mem_univ z)
  have far := far_sub (v := 1) (D := ⊤) (y := y) a trivial (Valuation.one_apply_le_one _)
  rw [Far, Valuation.one_apply_eq_one_iff.2 (sub_ne_zero.2 ha)] at far
  have k := killed (κ := 1) good_complex t good_complex (by simp) (by rwa [Far, map_one]) ⟨cov, fun x _ => by simpa using cov x⟩ r
  have e := unaugmented_eq t (fun _ _ _ => good_complex) d
  simp only [map_one, Valuation.one_apply_le_one, implies_true, setOf_true, inter_univ] at e
  simp only [Kills, one_smul] at k
  rw [e]; exact k

theorem triv_of_order (hL : IsLat L) (hy : IsOfFinOrder y) : ∃ L', Triv y L' := by
  obtain ⟨m, hm, e⟩ := hy.exists_pow_eq_one
  have le : L.map (m • LinearMap.id) ≤ L := by rintro _ ⟨a, ha, rfl⟩; exact nsmul_mem ha m
  refine ⟨_, hL.of_nsmul one_ne_zero (fun a ha => nsmul_mem (le ha) 1) fun a ha => ⟨m, hm.ne', a, ha, rfl⟩, le, ?_⟩
  rintro ⟨_, h⟩ ⟨a, ha, rfl⟩
  exact (y.map_nsmul_eq_pow m ⟨a, ha⟩).trans (by rw [← AddChar.pow_apply, e]; rfl)

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type}

def NormBoundedFunctions (a : ℂ) (T : Set (n × X.Φ → ℂ)) : Set ((n × X.Φ → ℂ) → ℂ) := {G | ∀ x ∈ T, ‖X.ι (G x)‖ ≤ ‖X.ι a‖}

variable {X} [Fintype n] {L L' : Submodule ℤ (n × X.Φ → ℂ)} {y : AddChar L ℂ} (hl : IsLat L) (hL : tors L = X.M n) (c : I → Chart X.ι L)

theorem meet_gen (s : List I) : meet (fun i => (c i).gen) s = {z | eqn (s.map fun i => ofChart hL (c i)) z ≠ 0} := by
  simp only [meet, eqn_ne, List.forall_mem_map, mem_gen hL]

theorem small_meet_tube_eq {s : List I} (hs : s ≠ []) (a : ℂ) : NormBoundedFunctions X a (meet (fun i => (c i).tube) s) =
    {G | ∀ x ∈ pts X n, val X (eqn (s.map fun i => ofChart hL (c i)) x) = 1 → val X (G x) ≤ val X a} := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil s hs
  refine Set.ext fun G => ⟨fun h x hx e => h x fun i hi => ?_, fun h x m => h x (hL.le (m i hi).1) ?_⟩
  · exact (mem_tube hL).2 ⟨hx, List.forall_mem_map.1 ((eqn_unit hx).1 e) i hi⟩
  · exact (eqn_unit (D := pts X n) (hL.le (m i hi).1)).2 (List.forall_mem_map.2 fun i hi => ((mem_tube hL).1 (m i hi)).2)

theorem unaugmented_cm : (unaugmented fun s => LineBundleSections₂ y (meet (fun i => (c i).gen) s) ∩ NormBoundedFunctions X 1 (meet (fun i => (c i).tube) s)) =
    unaugmented fun s => LineBundleSections₂ y {z | eqn (s.map fun i => ofChart hL (c i)) z ≠ 0} ∩
      {G | ∀ x ∈ pts X n, val X (eqn (s.map fun i => ofChart hL (c i)) x) = 1 → val X (G x) ≤ val X 1} := by
  funext s; rcases s with _ | ⟨i, s⟩
  · rfl
  · simp only [unaugmented]; rw [meet_gen hL, small_meet_tube_eq hL c (by simp)]

include hL in
theorem covers_cm (hc : ∀ z, ∃ i, emb X.Φ z ∈ (c i).tube) :
    ∃ u : Finset I, Covers (val X) (pts X n) fun i : u => (ofChart hL (c i)).f :=
  (X.finite_subcover hL c).imp fun u hu => (good_cm hL).covers (NeZero.ne _) (val_p X) <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi, m⟩ := mem_iUnion₂.1 (hu.ge (mem_iUnion.2 (hc x)))
    exact ⟨⟨i, hi⟩, ((mem_tube hL).1 m).2⟩

include hl hL

theorem good_sub : ∀ L' ≤ L, IsLat L' → Good (val X) (pts X n) L' := fun _ le h => good_cm ((tors_of_le hl h le).trans hL)

theorem exactAt_cm (hn : ∀ i, (c i).tube.Nonempty) (hc : ∀ z, ∃ i, emb X.Φ z ∈ (c i).tube)
    (far : ∀ L', Triv y L' → Far (val X) (pts X n) y 1) (a : ℂ) (r : ℕ) :
    ExactAt (unaugmented fun s => LineBundleSections₂ y (meet (fun i => (c i).gen) s) ∩ NormBoundedFunctions X 1 (meet (fun i => (c i).tube) s))
      (fun s => NormBoundedFunctions X a (meet (fun i => (c i).tube) s)) r := by
  rw [unaugmented_cm hL]
  intro f fS fN
  suffices h : ExactAt _ (fun s => {G : _ → ℂ | ∀ x ∈ pts X n, val X (eqn (s.map fun i => ofChart hL (c i)) x) = 1 → val X (G x) ≤ val X a}) r from
    (h f fS fun s hs => (small_meet_tube_eq hL c (List.ne_nil_of_length_pos (by omega)) a).le (fN s hs)).imp fun b hb => ⟨hb.1, fun s hs => by
      rcases eq_or_ne s [] with rfl | ne
      · simp [NormBoundedFunctions, show f [] = 0 from fS _ hs]
      · exact (small_meet_tube_eq hL c ne a).ge (hb.2 s hs)⟩
  by_cases t : ∃ L', Triv y L'
  swap
  · exact exactAt_infinite t _ a r
  obtain ⟨L', t⟩ := t
  obtain ⟨u, hu⟩ := covers_cm hL c hc
  rw [unaugmented_eq t (good_sub hl hL)]
  exact (killed (d := fun i => ofChart hL (c i)) (good_cm hL) t (good_sub hl hL _ t.le t.lat) (by simp) (far _ t) hu).modulo t
    (good_sub hl hL) (fun i => (hn i).imp fun _ => (mem_tube hL).1) a r

theorem torsion_cm (hc : ∀ z, ∃ i, emb X.Φ z ∈ (c i).tube) (hy : IsOfFinOrder y) (l : L) (r : ℕ) (f : List I → (n × X.Φ → ℂ) → ℂ)
    (hf : ∀ s, s.length = r + 1 → f s ∈ LineBundleSections₂ y (meet (fun i => (c i).gen) s) ∩ NormBoundedFunctions X 1 (meet (fun i => (c i).tube) s))
    (h0 : ∀ s, s.length = r + 2 → EqOn (cob f s) 0 (meet (fun i => (c i).gen) s)) : ∃ b : List I → (n × X.Φ → ℂ) → ℂ,
      (∀ s, s.length = r → b s ∈ unaugmented (fun s => LineBundleSections₂ y (meet (fun i => (c i).gen) s) ∩ NormBoundedFunctions X 1 (meet (fun i => (c i).tube) s)) s) ∧
      ∀ s, s.length = r + 1 → EqOn ((y l - 1) • f s - cob b s) 0 (meet (fun i => (c i).gen) s) := by
  obtain ⟨L', t⟩ := triv_of_order hl hy
  obtain ⟨u, hu⟩ := covers_cm hL c hc
  obtain ⟨m, hm, e⟩ := hy.exists_pow_eq_one
  have y1 : val X (y l) = 1 := (pow_eq_one_iff_of_nonneg (by positivity) hm.ne').1 (by rw [← map_pow, ← AddChar.pow_apply, e]; simp)
  have e := (unaugmented_cm (y := y) hL c).trans (unaugmented_eq t (good_sub hl hL) _)
  rw [e]; simp only [meet_gen hL] at h0 ⊢
  obtain ⟨b, bS, bN⟩ := killed (d := fun i => ofChart hL (c i)) (good_cm hL) t (good_sub hl hL _ t.le t.lat)
    (Valuation.map_sub_le _ y1.le (map_one _).le) (far_sub (D := pts X n) l (hL.le (mem_tors l.2)) y1.le) hu (r + 1) f
    (fun | i :: s, hs => (congrFun e (i :: s)).le (hf _ hs)) h0
  exact ⟨b, fun s hs => bS s (by omega), bN⟩

end ArtinSoluble.Z.K.CechAcyclicity
