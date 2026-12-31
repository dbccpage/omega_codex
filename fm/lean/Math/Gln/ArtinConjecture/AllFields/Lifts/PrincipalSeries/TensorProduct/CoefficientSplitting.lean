import Gln.ArtinConjecture.AllFields.Lifts.PrincipalSeries.TensorProduct.CompactInduction
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
open ArtinAllFields.Cx Ch Topology
open scoped Pointwise
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Fv)
open Top.PrincipalSeries₂ (cmp_ext cmp_part cmp_loc_self cmp_loc_ne)
variable {p N : ℕ} [Fact p.Prime] {K Λ W : Type} [Field K] [NumberField K] [CommRing Λ] [AddCommGroup W] [Module Λ W] (X : Side p K)
  {S S' : Set (Pl K)} {w : Pl K} {U : Subgroup (GA K N)} {π π' : Submodule Λ (GA K N → W)} {f : GA K N → W}

local macro "places " w:term:max S:term:max h:term:max : tactic => `(tactic| (
  refine cmp_ext fun v => ?_
  by_cases e : v = $w
  · rw [e]; simp [cmp_part, cmp_loc_self, mul_assoc, $h:term]
  · by_cases m : v ∈ $S <;> simp [cmp_part, cmp_loc_ne e, e, m, mul_assoc]))

def up (S : Set (Pl K)) (π : Submodule Λ (GA K N → W)) : Submodule Λ (GA K N → W) :=
  ⨅ x : GA K N, π.comap (LinearMap.funLeft Λ W fun a => x * part S a)

def ign (w : Pl K) : Submodule Λ (GA K N → W) where
  carrier := {f | ∀ a y, f (a * localToAdelicGL w y) = f a}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_up : f ∈ up S π ↔ ∀ x, (fun a => f (x * part S a)) ∈ π := Submodule.mem_iInf _

theorem up_inf : up S (π ⊓ π') = up S π ⊓ up S π' := by ext; simp [mem_up, forall_and]

theorem up_up (h : S ⊆ S') : up S' (up S π) = up S π := by
  ext f
  simp only [mem_up, map_mul, part_part, Set.inter_eq_right.2 h, ← mul_assoc]
  exact ⟨fun k x => by simpa using k x 1, fun k _ _ => k _⟩

theorem up_ign_eq_of_mem (h : w ∈ S) : up S (ign w : Submodule Λ (GA K N → W)) = ign w := by
  have this (y) : part S (localToAdelicGL w y : GA K N) = localToAdelicGL w y := by places w S h
  exact Submodule.ext fun f => mem_up.trans ⟨fun k a y => by simpa [this] using k a 1 y, fun k x a y => by simp [this, ← mul_assoc, k _ y]⟩

theorem mem_coef_inf : f ∈ coef S U (π' ⊓ π) ↔ f ∈ up S π' ∧ f ∈ coef S U π := by
  rw [mem_up]; exact (and_congr_left' forall_and).trans and_assoc

theorem coef_congr (e : S = S') (h : up S π = up S π') : coef S U π = coef S' U π' :=
  e ▸ Submodule.ext fun f => and_congr_left' (by rw [← mem_up, ← mem_up, h])

theorem cont_loc (v : Pl K) : Continuous (localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
  (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
    (continuous_id.matrix_elem i j))

theorem cont_cmp (v : Pl K) : Continuous fun a : GA K N => localComponentGL v a := Lc.continuous_evalGL v

variable {H : Subgroup (GL (Fin N) (Fv K w))} {χ : H →* Λˣ}

variable (χ f) in
def IndAt : Prop := (∀ a (h : H), f (a * localToAdelicGL w h.1) = χ h • f a) ∧ ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ h : H, localComponentGL w a * h.1 ∈ C

theorem mem_sph (hw : w ∉ S) (hU : IsLevelSubgroup p U) (full : ∀ u ∈ cong 1 K N, part {w} u ∈ U) (f) :
    f ∈ coef S U π ↔ IndAt f (1 : Loc.maxCompact (Fin N) (Fv K w) →* Λˣ) ∧ f ∈ coef (insert w S) U (up S π) := by
  have e := mem_up.symm.trans ((SetLike.ext_iff.1 (up_up (π := π) (Set.subset_insert w S)) f).trans mem_up)
  constructor
  · rintro ⟨a, b, c, C, k, z⟩
    refine ⟨⟨fun x h => ?_, _, k.image (cont_cmp w), fun x n => ⟨1, _, not_imp_comm.1 (z x) n, by simp [cmp_part, hw]⟩⟩, e.2 a,
      fun u m x => .trans (congrArg f (by places w S hw)) (b _ (hU.part {w}ᶜ u m) x), c, _, k.image (Lc.continuous_part {w}ᶜ),
      fun x n => z x fun m => n ⟨_, m, by places w S hw⟩⟩
    obtain ⟨u, m, e⟩ := (Top.PrincipalSeries₂.map_cong_one w).ge ⟨_, h.2, rfl⟩
    rw [← e, MonoidHom.one_apply, one_smul]
    exact .trans (congrArg f (by places w S hw)) (b _ (full u m) x)
  · rintro ⟨⟨r, C', k', z'⟩, a, b, c, C, k, z⟩
    refine ⟨e.1 a, fun u m x => ?_, c, _, k.mul ((k'.mul Loc.isCompact_maxCompact).image (cont_loc w)), fun x => not_imp_comm.1 fun n => ?_⟩
    · refine .trans (congrArg f ?_) (((r _ ⟨_, Top.PrincipalSeries₂.mem_maximalCompactSubgroup_iff.1 (Top.PrincipalSeries₂.cong_le p (hU.le m)) w⟩).trans (one_smul ..)).trans (b u m x))
      places w S hw
    · obtain ⟨h, m⟩ := z' x n
      exact ⟨_, not_imp_comm.1 (z x) n, _, ⟨_, ⟨_, m, _, h⁻¹.2, rfl⟩, rfl⟩, by places w S hw⟩

theorem slice_mem (hw : w ∉ S) (h : f ∈ coef (insert w S) U (up S π)) (y) :
    (fun a => f (part {w}ᶜ a * localToAdelicGL w y)) ∈ coef (insert w S) U (ign w ⊓ up S π) := by
  obtain ⟨a, b, c, C, k, z⟩ := h
  rw [← mem_up, up_up (Set.subset_insert ..), mem_up] at a
  refine ⟨fun x => ⟨fun _ _ => congrArg f (by places w S hw), mem_up.2 fun x' => ?_⟩, fun u m x => .trans (congrArg f (by places w S hw)) (b u m _), ?_,
    C, k, fun x n => z _ fun m => n (Set.mem_of_eq_of_mem (by places w S hw) m)⟩
  · exact Set.mem_of_eq_of_mem (funext fun _ => congrArg f (by places w S hw)) (a (part {w}ᶜ (x * part (insert w S) x') * localToAdelicGL w y))
  · filter_upwards [((Lc.continuous_part {w}ᶜ).tendsto' 1 1 (map_one _)).eventually c] with x h a
    rw [map_mul, mul_assoc, h]

theorem pure_mem (hw : w ∉ S) (h : f ∈ coef (insert w S) U (ign w ⊓ up S π)) {φ : _ → Λ} (i : Ind.IsInd χ φ) :
    IndAt (fun a => φ (localComponentGL w a) • f a) χ ∧ (fun a => φ (localComponentGL w a) • f a) ∈ coef (insert w S) U (up S π) := by
  rw [mem_coef_inf, up_ign_eq_of_mem (Set.mem_insert ..)] at h
  obtain ⟨g, a, b, c, C, k, z⟩ := h
  obtain ⟨C', k', z'⟩ := i.cpt
  refine ⟨⟨fun x h => by simp [g x h, cmp_loc_self, i.eqv], C', k', fun x n => z' _ (left_ne_zero_of_smul n)⟩, (mem_up (f := fun a : GA K N => φ (localComponentGL w a) • f a)).1 ?_,
    fun u m x => by simp [b u m, cmp_part], ?_, C, k, fun x n => by simp [z x n]⟩
  · rw [← mem_up] at a
    rw [up_up (Set.subset_insert ..), mem_up] at a ⊢
    exact fun x => Set.mem_of_eq_of_mem (funext fun _ => by simp [cmp_part, hw]) (π.smul_mem (φ (localComponentGL w x)) (a x))
  · filter_upwards [c, ((cont_cmp w).tendsto' 1 1 (map_one _)).eventually i.smooth] with x h h' a
    rw [map_mul, h, h']

theorem same_coef [Algebra ℤ_[p] Λ] {A k} (m : IsMod A χ k) (hw : w ∉ S) (hV : ∀ f, f ∈ coef S' U π' ↔ IndAt f χ ∧ f ∈ coef (insert w S) U (up S π)) :
    Same (restrictionTensor ((localComponentGL w).comp X.emb) A (.of (coefRep X (insert w S) U (ign w ⊓ up S π)))) (.of (coefRep X S' U π')) := by
  have mem (f : coef S' U π') := (hV _).1 f.2
  obtain ⟨σ, hσ⟩ : ∃ σ : coef S' U π' →ₗ[Λ] GL (Fin N) (Fv K w) → coef (insert w S) U (ign w ⊓ up S π),
      ∀ f y a, (σ f y).1 a = f.1 (part {w}ᶜ a * localToAdelicGL w y) :=
    ⟨⟨⟨fun f y => ⟨_, slice_mem hw (mem f).2 y⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  have sp (a : GA K N) : part {w}ᶜ a * localToAdelicGL w (localComponentGL w a) = a := by places w S hw
  refine m.same _ σ (fun f g e => Subtype.ext (funext fun a => by rw [← sp a, ← hσ, ← hσ, e])) (fun f => ?_) (fun l b => ?_)
    fun g f y => Subtype.ext (funext fun a => ?_)
  · obtain ⟨r, C, c, z⟩ := (mem f).1
    refine ⟨fun y h => Subtype.ext (funext fun a => by simp [hσ, ← mul_assoc, r]), Ind.lc_of_smooth ?_, C, c, fun y n => ?_⟩
    · filter_upwards [((cont_loc w).tendsto' 1 1 (map_one _)).eventually f.2.2.2.1] with x h y
      refine Subtype.ext (funext fun a => ?_)
      rw [hσ, hσ]
      exact .trans (congrArg f.1 (by places w S hw)) (h _)
    · obtain ⟨a, n⟩ := Function.ne_iff.1 (mt Subtype.ext n)
      rw [hσ] at n
      simpa [cmp_part, cmp_loc_self] using z _ n
  · refine ⟨⟨_, (hV _).2 (pure_mem hw b.2 (m.ind l))⟩, fun y => Subtype.ext (funext fun a => ?_)⟩
    have g := (up_ign_eq_of_mem (Set.mem_insert ..)).le (mem_coef_inf.1 b.2).1
    simp [hσ, cmp_part, cmp_loc_self, g _ y, (g _ _).symm.trans (congrArg b.1 (sp a))]
  · refine (hσ ..).trans (.trans (congrArg f.1 ?_) (hσ f _ ((X.emb g)⁻¹ * a)).symm)
    places w S hw

end ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
