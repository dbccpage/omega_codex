import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ChangeOfRings
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Lo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

theorem exists_form {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {Q : Ideal R} [Q.IsPrime] (h : Module.annihilator R M ≤ Q) :
    ∃ ν : M →ₗ[R] R ⧸ Q, ∃ x, ν x ≠ 0 := by
  have : Nontrivial (TensorProduct R Q.ResidueField M) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨Q, ‹_›⟩).1 (Module.mem_support_iff_of_finite.2 h)
  have := (LinearMap.liftBaseChangeEquiv (R := R) (M := M) (N := Q.ResidueField) Q.ResidueField).toEquiv.nontrivial
  obtain ⟨l, ne⟩ := exists_ne (0 : M →ₗ[R] Q.ResidueField)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨u, hu⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (R ⧸ Q)) s l
  have : ⊤ ≤ (LinearMap.range (IsScalarTower.toAlgHom R (R ⧸ Q) Q.ResidueField).toLinearMap).comap (u.1 • l) := hs ▸ Submodule.span_le.2 hu
  obtain ⟨ν, e⟩ : ∃ ν, (IsScalarTower.toAlgHom R (R ⧸ Q) Q.ResidueField).toLinearMap ∘ₗ ν = u.1 • l :=
    ⟨_, LinearMap.codRestrictOfInjective_comp _ _ (IsFractionRing.injective (R ⧸ Q) Q.ResidueField) fun _ => this trivial⟩
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ne
  refine ⟨ν, x, fun z => hx ((IsLocalization.map_units Q.ResidueField u).mul_right_eq_zero.1 ?_)⟩
  rw [← Algebra.smul_def, ← LinearMap.smul_apply, ← e, LinearMap.comp_apply, z, LinearMap.map_zero]

theorem exists_normal {R B : Type} [CommRing R] [CommRing B] [IsDomain B] {P : Ideal R} (pr : P.IsPrime) (_ : IsNoetherianRing (R ⧸ P)) (g : R →+* B)
    (le : P ≤ RingHom.ker g) (h : ¬ RingHom.ker g ≤ P) : ∃ ν : RingHom.ker g →ₛₗ[g] B, (∀ x, x.1 ∈ P → ν x = 0) ∧ ∃ x, ν x ≠ 0 := by
  have : IsNoetherian R (R ⧸ P) := (LinearMap.isNoetherian_iff_of_bijective (⟨.id _, fun _ => Ideal.Quotient.mk_surjective.forall.2 fun _ => rfl⟩ :
    R ⧸ P →ₛₗ[Ideal.Quotient.mk P] R ⧸ P) Function.bijective_id).2 ‹_›
  have := RingHom.ker_isPrime g
  obtain ⟨r, hr, n⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨ν, ⟨_, x, hx, rfl⟩, ne⟩ := exists_form (M := Submodule.map P.mkQ (RingHom.ker g)) (Q := RingHom.ker g) fun a ha =>
    le ((pr.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val (Module.mem_annihilator.1 ha ⟨_, r, hr, rfl⟩)))).resolve_right n)
  obtain ⟨i, hi⟩ : ∃ i : R ⧸ RingHom.ker g →ₛₗ[g] B, Function.Injective i :=
    ⟨⟨⟨g.kerLift, g.kerLift.map_add⟩, fun a => Ideal.Quotient.mk_surjective.forall.2 (g.map_mul a)⟩, g.kerLift_injective⟩
  refine ⟨i.comp (ν.comp (P.mkQ.submoduleMap (RingHom.ker g))), fun x m => ?_, ⟨x, hx⟩, (map_ne_zero_iff i hi).2 ne⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, show P.mkQ.submoduleMap _ x = 0 from Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 m), map_zero, map_zero]

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔠 : Cond D.K} {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {σ U : Type} [CommRing U] [Algebra O U]

theorem r_alg (a : E.Λ) : R.r (algebraMap _ _ a) = algebraMap _ _ a := R.r.commutes _
theorem r_onto : Function.Surjective R.r := fun a => ⟨_, R.r.commutes a⟩

variable (R) in
def cj (f : U →ₐ[O] E.Λ) : Tay E U R := ⟨(IsScalarTower.toAlgHom O E.Λ R).comp f, f, fun _ => r_alg _, _, Submodule.fg_span_singleton 1,
  fun a => Submodule.mem_span_singleton.2 ⟨f a, (Algebra.algebraMap_eq_smul_one _).symm⟩⟩
def bar (f : U →ₐ[O] E.Λ) : U →+* E.κ := (algebraMap _ _).comp f.toRingHom

theorem ker_le_cj_ker (f : U →ₐ[O] E.Λ) : RingHom.ker f ≤ (cj R f).ker := fun a (h : f a = 0) => by simp [cj, h]
theorem map_r (x : Tay E U R) : x.map (R' := Form.base E.κ) R.r = cj _ x.pt := Tay.ext (DFunLike.ext _ _ x.res) rfl
theorem r_comp (x : Tay E U R) : R.r ∘ x.f = bar x.pt := funext x.res

theorem jet_of_tan {g : U →ₐ[O] E.Λ} {d} (h : d ∈ Tan g ∅) : ∃ (R : ArtinLocalAlgebra E.κ) (x : Tay E U R), x.pt = g ∧ ∀ a, g a = 0 → (x.f a = 0 ↔ d a = 0) := by
  obtain ⟨R, j, e, sq, ne⟩ := Form.exists_var (Form.base E.κ) 1
  have r : R.r e = 0 := (IsNilpotent.map ⟨_, sq⟩ R.r).eq_zero
  have d1 : d 1 = 0 := by simpa using h.1 1 1
  let i := (IsScalarTower.toAlgHom O E.Λ R).toLinearMap
  obtain ⟨f, k⟩ : ∃ f : U →ₐ[O] R, ∀ a, f a = algebraMap _ _ (g a) + e * algebraMap _ _ (d a) :=
    ⟨.ofLinearMap (i ∘ₗ g.toLinearMap + e • i ∘ₗ d) (by simp [i, d1]) fun a b => by
      simp [i, h.1]; linear_combination -(algebraMap _ R (d a) * algebraMap _ R (d b)) * sq, fun _ => rfl⟩
  refine ⟨R, ⟨f, g, by simp [k, r, r_alg], _, Submodule.fg_span (Set.toFinite {1, e}), fun a =>
    Submodule.mem_span_pair.2 ⟨g a, d a, by simp [k, Algebra.smul_def, mul_comm]⟩⟩, rfl, fun a z => ⟨fun c => ?_, fun c => by simp [k, z, c]⟩⟩
  refine (FaithfulSMul.algebraMap_eq_zero_iff E.Λ E.κ).1 (ne _ ?_)
  rw [show j (algebraMap E.Λ E.κ (d a)) = algebraMap _ _ (d a) from j.commutes _]
  simpa [k, z] using c

include p in
theorem le_of_jets {P : Ideal (Ser O σ)} (pr : P.IsPrime) (no : IsNoetherianRing (_ ⧸ P)) (g : Ser O σ →ₐ[O] E.Λ) [IsLocalHom g] (le : P ≤ RingHom.ker g)
    (h : ∀ (R : ArtinLocalAlgebra E.κ) (x : Tay E _ R), x.pt = g → P ≤ x.ker → RingHom.ker g ≤ x.ker) : RingHom.ker g ≤ P := by
  by_contra n
  have := (algebraMap E.Λ E.κ).charZero
  have := FlaggedLoci.noeth le no
  obtain ⟨ν, z, r, ne⟩ := exists_normal pr no g.toRingHom le n
  obtain ⟨d, hd, u, u0, e⟩ := exists_tan_of_normal g ν
  obtain ⟨R, x, pt, k⟩ := jet_of_tan hd
  exact mul_ne_zero u0 ne ((e r).symm.trans ((k r r.2).1 (h R x pt (fun a m => (k a (le m)).2 ((e ⟨a, le m⟩).trans (mul_eq_zero_of_right _ (z _ m)))) r.2)))

include p in
theorem lift_jet {g : U →ₐ[O] Ser O σ} {𝔠 I} (f : Ser O σ →ₐ[O] E.Λ) [i : IsLocalHom f] (s : SmoothAt g 𝔠 I (RingHom.ker f)) (y : Tay E U R) (hy : 𝔠 ≤ y.ker)
    (e : y.pt = f.comp g) : ∃ z : Tay E _ R, I ≤ z.ker ∧ z.pt = f ∧ z.f.comp g = y.f := by
  have : IsLocalHom (cj (Form.base E.κ) f).pt := i
  obtain ⟨z, a, b, c⟩ := (cj (Form.base E.κ) f).lift s (s.mem.trans (ker_le_cj_ker f)) (f := R.r) r_onto hy (by rw [map_r, e]; rfl)
  exact ⟨z, a, congrArg Tay.pt b, congrArg Tay.f c⟩

theorem flag_map {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (z : f 0 = 0) (t) (y : TriangularComponentFamily D n R) : (flag t y).map f = flag (f ∘ t) fun v g => (y v g).map f := by
  simp [flag, Loc.map, Par.map, El.map, z]

variable {t : Fin n → R} {y : TriangularComponentFamily D n R}

theorem Flag.exists_jet (h : Flag 𝔠 O E.Λ t y) (e : par y = y) (f : PlainLocalUniversalRing O D Empty n →ₐ[O] E.Λ) [IsLocalHom f] (r : (flag t y).map R.r = (uQ O D Empty n).map (bar f)) :
    ∃ x : Tay E _ R, conditionLocalIdeal₂ O n 𝔠 ≤ x.ker ∧ x.pt = f ∧ (uQ O D Empty n).map x.f = flag t y := by
  obtain ⟨x, ⟨rfl, k⟩, -⟩ := Tay.existsUnique f (Sum.forall.2 ⟨fun a => by
    have := congrArg (·.co a) r
    simp only [Rep.loc_co_map, uQ, co_of] at this; exact this, nofun⟩) (h.isPlLoc (l := Empty.elim) e).fg
  have : (uQ O D Empty n).map x.f = flag t y := by simp only [uQ, map_of, k, Sum.elim_inl, of_co]
  exact ⟨x, sup_le ((std.jet_loc_iff x).2 (this ▸ h.isPlLoc e)) ((ideal_le_ker _).2 (this ▸ h.ideal)), rfl, this⟩

theorem of_jet (x : Tay E (PlainUniversalRing O D Empty n) R) (_ : IsLocalHom x.pt) (h : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ x.ker) : IsPlainSolution 0 D.F E.Λ S x.sol ∧
    Flag 𝔠 O E.Λ x.sol.t (ys x.sol.toLoc) ∧ par (ys x.sol.toLoc) = ys x.sol.toLoc ∧ flag x.sol.t (ys x.sol.toLoc) = x.sol.toLoc :=
  have s := (std.jet_iff x).1 (le_sup_left.trans h)
  ⟨s, of_isPlLoc s.toIsPlainLocalData ((ideal_le_ker x.f).1 (le_sup_right.trans h))⟩

def eraseLoc {R : Type} [Zero R] (Z : Set ℕ) (P : Loc D.K n R) : Loc D.K n R :=
  { P with c := fun v g => ⟨.of fun i k => if Across Z i k then 0 else (P.c v g).y i k, (P.c v g).e⟩ }

theorem map_erase {R : Type} [Zero R] (Z) (f : 𝕃 O D.K n → R) (z : f 0 = 0) : ((uL O D.K n).map (erase O n fun _ => Z)).map f = eraseLoc Z ((uL O D.K n).map f) := by
  have m (a) : (uL O D.K n).co a ∈ maximalIdeal _ := by rw [uL, co_of]; exact Ser.X_mem a
  rw [erase, Loc.map_hom]
  · ext <;> simp [eraseLoc, apply_ite f, z]
  rintro (a | j | ⟨v, g, ⟨i, k⟩ | j⟩)
  · exact m (.par a)
  · exact m (.t j)
  · simp only [Loc.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.of_apply]
    split_ifs with h
    exacts [by rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (FlaggedLoci.across_ne h)), sub_zero]; exact zero_mem _, m (.c v g (.y i k))]
  · exact m (.c v g (.e j))

theorem Flag.exists_ext (c : IsPar 𝔠 n) {m} (hm : m = n / 2) (h : Flag { 𝔠 with cut := 𝔠.cut ⊔ fun _ => {m} } O E.Λ t y) (e : par y = y)
    (f : PlainLocalUniversalRing O D Empty n →ₐ[O] E.Λ) [IsLocalHom f] (l : conditionLocalIdeal₂ O n 𝔠 ≤ RingHom.ker f) (av : (uQ O D Empty n).Avoids O 1 (RingHom.ker f))
    (r : (flag t y).map R.r = eraseLoc {m} ((uQ O D Empty n).map (bar f))) : ∃ L : Loc D.K n R, IsPlainLocalData 0 D.F E.Λ L Empty.elim ∧ 𝔠.ideal O L = ⊥ ∧
      L.map R.r = (uQ O D Empty n).map (bar f) ∧ L.t = t ∧ ∀ v g (i k : Fin (n + 1)), ¬ Across {m} i k → (L.c v g).y i k = y v g i k := by
  obtain ⟨j, hj⟩ : ∃ j : _ →ₐ[O] _, (uQ O D Empty n).map j = uL O D.K n := ⟨_, map_ev (fun a => by rw [uL, co_of]; exact Ser.X_mem a) Empty.elim⟩
  have ji : j.comp (inc O D n) = .id O _ := Ser.hom_ext _ _ (X_eq (show (uL O D.K n).map _ = uL O D.K n by rw [map_comp, map_inc, hj]))
  obtain ⟨x, x1, x2, x3⟩ := h.exists_jet e (((f.comp (inc O D n)).comp (erase O n fun _ => {m})).comp j) (r.trans (by
    show _ = (((uQ O D Empty n).map j).map (erase O n fun _ => {m})).map (bar (f.comp (inc O D n)))
    rw [hj, map_erase _ _ (map_zero _), ← map_inc]; rfl))
  obtain ⟨z, z1, z2, z3⟩ := lift_jet (f.comp (inc O D n)) (c.toValid.smooth_erase D.f1 (RingHom.ker_isPrime (f.comp (inc O D n))) (fun _ a => l (inc_le a))
    ((avoids_comap (𝔭 := RingHom.ker f) map_inc).2 av) (fun _ => {m}) fun _ _ => .inl (hm ▸ subset_rfl)) (x.comp (inc O D n)) (fun _ a => x1 (inc_le a))
    (by rw [Tay.comp_pt, x2, AlgHom.comp_assoc, ji, AlgHom.comp_id])
  have pt : (z.comp (ret O D n)).pt = f := by rw [Tay.comp_pt, z2]; exact AlgHom.ext fun a => (RingHom.sub_mem_ker_iff f).1 (l (inc_ret a))
  have : IsLocalHom (z.comp (ret O D n)).pt := by rwa [pt]
  have k : conditionLocalIdeal₂ O n 𝔠 ≤ (z.comp (ret O D n)).ker := fun _ a => z1 (ret_le c a)
  have er : eraseLoc {m} ((uL O D.K n).map z.f) = flag t y := by rw [← map_erase _ _ (map_zero _), ← map_comp, z3, Tay.comp_f, map_comp, map_inc, x3]
  refine ⟨(uQ O D Empty n).map (z.comp (ret O D n)).f, (congrArg _ (Subsingleton.elim _ _)).mp ((std.jet_loc_iff _).1 (le_sup_left.trans k)),
    (ideal_le_ker _).1 (le_sup_right.trans k), by rw [← pt, ← r_comp]; rfl, ?_⟩
  rw [Tay.comp_f, map_comp, map_ret, parLoc_map _ (map_zero _)]
  refine ⟨congrArg (·.t) er, fun v g i k n => ?_⟩
  rw [← e, ← show ys _ = y from congrArg ys er]
  simp only [parLoc, flag, par]; split
  exacts [(if_neg n).symm, (if_neg (mt across_symm n)).symm]
end ArtinAllFields.EF.LocalAtP.Lo
