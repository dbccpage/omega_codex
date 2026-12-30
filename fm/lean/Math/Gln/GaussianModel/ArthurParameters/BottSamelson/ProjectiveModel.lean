import Gln.GaussianModel.ArthurParameters.BottSamelson.Tower
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Mathlib.Algebra.MvPolynomial.Nilpotent

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix RamanujanBound Variety
open scoped MatrixGroups
variable {k R P : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup P]

theorem const_of_isUnit {f : StepCoordinateRing k} (u : IsUnit f) : ∃ c, algebraMap k _ c = f :=
  (MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (u.map (value (general k)))).imp fun _ e => general_injective (by simp [e.2])

theorem Gal.exists_lift {I : Ideal R} (nil : IsNilpotent I) (m : Gal (R ⧸ I)) : ∃ l : Gal R, l.map (Ideal.Quotient.mk I) = m := by
  suffices ∀ m : SL(2, R ⧸ I), ∃ l : SL(2, R), l.map (Ideal.Quotient.mk I) = m by choose l e using this; exact ⟨l ∘ m, funext fun _ => e _⟩
  intro m
  choose l e using fun a b => Ideal.Quotient.mk_surjective (m a b)
  have d : Ideal.Quotient.mk I (l 0 0 * l 1 1 - l 0 1 * l 1 0) = 1 := by simp [e, SL2.det_eq]
  obtain ⟨c, f⟩ := (nil.isUnit_quotient_mk_iff.1 (d ▸ isUnit_one)).exists_right_inv
  have : Ideal.Quotient.mk I c = 1 := by simpa only [map_mul, d, one_mul, map_one] using congr(Ideal.Quotient.mk I $f)
  exact ⟨⟨!![l 0 0, l 0 1; c * l 1 0, c * l 1 1], by rw [det_fin_two_of]; linear_combination f⟩, by apply SL2.ext <;> simp [e, this]⟩

theorem mem_radical_of_mul [IsDomain R] [IsNoetherianRing R] {V I : Ideal R} {a : R} (ne : V ≠ ⊥)
    (h : V ≤ Submodule.comap (LinearMap.mulLeft R a) (I * V)) : a ∈ I.radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun p ⟨le, _⟩ => by_contra fun no => ne ?_
  let φ := algebraMap R (Localization.AtPrime p)
  refine (Ideal.map_eq_bot_iff_of_injective (f := φ) (FaithfulSMul.algebraMap_injective _ _)).1 <|
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I.map φ) _ (IsNoetherian.noetherian _) (Ideal.map_le_iff_le_comap.2 fun v m => ?_)
      ((Ideal.map_mono le).trans (Localization.AtPrime.map_eq_maximalIdeal.le.trans (IsLocalRing.maximalIdeal_le_jacobson _)))
  have : φ (a * v) ∈ (I * V).map φ := Ideal.mem_map_of_mem φ (h m)
  rwa [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨a, no⟩ : p.primeCompl)), Ideal.map_mul] at this

namespace Tower
variable (T : Tower k P) (d : ℕ)

theorem nonempty_model : Nonempty (T.Model d) := by
  induction d with
  | succ d ih => exact ih.some.exists_succ.nonempty
  | zero =>
    have : Module.Finite k (⊥ : Subalgebra k (StepCoordinateRing k)) := inferInstance
    let F : Frame k T.γ := ⟨⊥, ⊤, ⟨∅, by simp⟩, {1}, by simp⟩
    refine ⟨F, bot_le, Ideal.map_top _, fun _ _ => nofun, fun φ _ => ⟨1, by rintro ⟨_, c, rfl⟩; exact ((value 1).commutes c).trans (φ.commutes c).symm⟩,
      inferInstance, F.finiteType, IsNoetherian.noetherian (M := (⊥ : Subalgebra k (StepCoordinateRing k))) _,
      (inferInstance : AddGroup.FG (Fin 0 → ℤ)), 0, fun x g => .of_forall fun _ => ?_, fun _ _ => ⟨1, trivial⟩⟩
    exact Set.mem_of_eq_of_mem (Subsingleton.elim (α := Fin 0 → ℤ) _ _) x.cone.zero_mem

namespace Model
variable {T d} (M : T.Model d)

abbrev X : Variety k := M.variety (plain P d)

def coords {K : Type} [Field K] [Algebra k K] (m : Gal K) : M.X.Coords K :=
  ⟨(value m).comp M.A.val, fun h => bot_ne_top (M.eq_top m fun _ p => Ideal.le_radical (h p))⟩

theorem coords_surjective {K : Type} [Field K] [Algebra k K] (v : M.X.Coords K) : ∃ m, M.coords m = v :=
  have ⟨_, m, ne⟩ := Set.not_subset.1 v.relevant
  (M.lift v.eval (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ m) (Ne.isUnit ne))).imp fun _ e => Coords.ext (AlgHom.ext e)

instance : IsDomain M.X.A := inferInstanceAs (IsDomain M.A)
instance : M.X.Integral := ⟨⟨⊥, fun h => (M.coords (1 : Gal k)).relevant (h.trans bot_le)⟩, bot_le⟩

theorem smooth (J) : M.X.SmoothAlong J := fun x _ => .of_comp_surjective fun B _ _ I sq ψ => by
  have unit (a : x.ideal.primeCompl) := (IsLocalization.map_units (Localization.AtPrime x.ideal) a).map ψ
  obtain ⟨s, p, q⟩ := Set.not_subset.1 x.relevant
  obtain ⟨m, e⟩ := M.lift (ψ.comp (IsScalarTower.toAlgHom k M.X.A _)) (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ p) (unit ⟨s, q⟩))
  obtain ⟨m, rfl⟩ := m.exists_lift ⟨2, sq⟩
  replace e (f : M.A) := (map_value (Ideal.Quotient.mkₐ k I) m f.1).trans (e f)
  refine ⟨IsLocalization.liftAlgHom (M := x.ideal.primeCompl) (f := (value m).comp M.A.val)
    fun a => (IsNilpotent.isUnit_quotient_mk_iff ⟨2, sq⟩).1 (by convert unit a; exact e a.1), IsLocalization.algHom_ext x.ideal.primeCompl (AlgHom.ext fun f => ?_)⟩
  refine .trans ?_ (e f)
  simp [Algebra.algHom]; rfl

theorem pt_eq_iff {m m' : Gal k} : (M.coords m').pt = (M.coords m).pt ↔ ∃ χ, T.Same d (Word.scale (fun j a => plain P d (T.γ j a)) χ m) m' :=
  Coords.pt_eq_iff.trans <| exists_congr fun χ => ⟨fun h => M.same (M.induction
    (fun _ f p => (forms_comp (plain P d) p k χ m).trans (h _ f (forms_comp (plain P d) p)).symm) (by simp +contextual)),
    fun h _ f p => (M.le f.2 k _ _ h).symm.trans (p k χ m)⟩

theorem exists_larger {F : Set (StepCoordinateRing k)} (finF : F.Finite) (homF : F ⊆ homogeneous k T.γ) (inv : F ⊆ T.invariants d) :
    ∃ N : T.Model d, M.A ≤ N.A ∧ F ⊆ N.A := by
  obtain ⟨⟨G, finG, homG, gen⟩, J, fin, hom, span⟩ := And.intro M.gens M.irr_gens
  let A := Algebra.adjoin k (G ∪ F)
  have le : M.A ≤ A := gen ▸ Algebra.adjoin_mono Set.subset_union_left
  replace inv : A ≤ T.invariants d := Algebra.adjoin_le (Set.union_subset (fun f m => M.le (gen.le (Algebra.subset_adjoin m))) inv)
  let N : Frame k T.γ := ⟨A, M.irr.map (Subalgebra.inclusion le), ⟨_, finG.union finF, Set.union_subset homG homF, rfl⟩,
    _, fin.image (Subalgebra.inclusion le), Set.forall_mem_image.2 hom, by rw [← Ideal.map_span, span]⟩
  refine ⟨⟨N, inv, (Ideal.map_mapₐ _ _).trans M.relevant, fun h => M.same fun f => h (Subalgebra.inclusion le f), fun φ top => ?_, ?_⟩, le,
    fun f m => Algebra.subset_adjoin (.inr m)⟩
  · refine (M.lift _ ((Ideal.map_mapₐ _ _).symm.trans top)).imp fun m e f => M.ext m fun s p => (M.exists_pow_mul p (inv f.2)).imp fun n q => ?_
    have : value m (s.1 ^ n * f.1) = φ (Subalgebra.inclusion le s ^ n * f) := e ⟨_, q⟩
    simpa [e] using this
  obtain ⟨h, pol⟩ := Projective.exists_polarises (X := M.X)
  have deep (a : A) : ∀ᶠ n : ℕ in .atTop, ∀ s ∈ M.X.deg (n • h), a.1 * s.1 ∈ M.A := by
    let I : Ideal M.A := ⟨⟨⟨{s | a.1 * s.1 ∈ M.A}, by simp +contextual [mul_add, add_mem]⟩, by simp⟩,
      fun c s (p : _ ∈ M.A) => by simpa [mul_left_comm] using mul_mem c.2 p⟩
    obtain ⟨r, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := I) (fun s p => (M.exists_pow_mul p (inv a.2)).imp fun _ q => by rwa [mul_comm] at q) M.X.irr_fg
    exact (pol.eventually_mem_pow 0 r).mono fun n p s q => l (p s (by rwa [zero_add]))
  have : AddGroup.FG (Fin d → ℤ) := Projective.fg_group (X := M.X)
  let f : Variety.Map (N.variety (plain P d)) M.X := ⟨(Subalgebra.inclusion le).toRingHom, .id _, id, Ideal.le_radical⟩
  refine ⟨inferInstance, N.finiteType, (Submodule.fg_span_singleton (1 : A)).of_le fun a p => ?_, this, h,
    fun x g => (pol.ample (f.pt x) g).mono fun n ⟨a, p, q⟩ => ⟨_, f.map_mem p, mt (f.mem_pt p).2 q⟩, fun {j a} pos p => ?_⟩
  · obtain ⟨n, st, s, q, ne⟩ := ((deep a).and (pol.ample (M.coords (1 : Gal k)).pt 0)).exists
    have int : IsIntegral k a.1 := isIntegral_of_smul_mem_submodule ((M.X.deg (n • h)).map M.A.val.toLinearMap)
      ((Submodule.ne_bot_iff _).2 ⟨s.1, ⟨s, by rwa [zero_add] at q, rfl⟩, fun e => ne (Set.mem_of_eq_of_mem (Subtype.ext e) (Ideal.zero_mem _))⟩)
      ((M.X.fg_deg _).map _) _ (by rintro _ ⟨s, q, rfl⟩; exact ⟨⟨_, st s q⟩, (N.variety (plain P d)).mul_mem p (f.map_mem q) (zero_add _), rfl⟩)
    obtain ⟨c, e⟩ : ∃ c, algebraMap k _ c = a.1 := (eq_or_ne a.1 0).elim (fun e => ⟨0, by simp [e]⟩) fun ne => const_of_isUnit (int.isUnit ne)
    exact Submodule.mem_span_singleton.2 ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one c).symm.trans e)⟩
  obtain ⟨n₀, mul⟩ := pol.exists_mul_deg
  obtain ⟨n₁, irr⟩ := Filter.eventually_atTop.1 (pol.eventually_mem_pow 0 1)
  obtain ⟨n, ⟨st, s, q, ne⟩, big⟩ := (((deep (a ^ (n₀ + n₁))).and (pol.ample (M.coords (1 : Gal k)).pt 0)).and (Filter.eventually_ge_atTop n₀)).exists
  have : IsNoetherianRing N.A := have := N.finiteType; Algebra.FiniteType.isNoetherianRing k _
  let V : Ideal N.A := .span (f.ring '' M.X.deg (n • h))
  refine Ideal.mem_radical_of_pow_mem (m := n₀ + n₁) (mem_radical_of_mul (V := V) (fun e => ne ?_) (Ideal.span_le.2 (Set.forall_mem_image.2 fun s q => ?_)))
  · exact Set.mem_of_eq_of_mem (Subalgebra.inclusion_injective le (Ideal.span_eq_bot.1 e _ ⟨s, by rwa [zero_add] at q, rfl⟩)) (Ideal.zero_mem _)
  have : (⟨_, st s q⟩ : M.X.A) ∈ M.X.deg (((n₀ + n₁) * j + n) • h) :=
    (N.variety (plain P d)).mul_mem (SetLike.pow_mem_graded (n₀ + n₁) p) (f.map_mem q) (by rw [add_smul _ n, mul_smul]; rfl)
  rw [← mul _ (by nlinarith) _ big] at this
  exact Submodule.mul_induction_on (C := fun x => f.ring x ∈ N.irr * V) this (fun b p c q => (map_mul f.ring b c).symm ▸ Ideal.mul_mem_mul
    (Ideal.mem_map_of_mem _ ((pow_one M.X.irr).le (irr ((n₀ + n₁) * j) (by nlinarith) b (by rwa [zero_add])))) (Ideal.subset_span ⟨c, q, rfl⟩))
    fun _ _ p q => (map_add f.ring _ _).symm ▸ add_mem p q

end Model
end Tower
end ArthurParameters.Word
