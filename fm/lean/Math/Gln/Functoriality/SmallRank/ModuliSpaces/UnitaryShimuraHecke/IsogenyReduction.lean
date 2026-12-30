import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyKernelCount
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl IntegralPointsContraction
namespace SpecialisationMapLemmas
section
variable {R S : Type} [CommRing R] [CommRing S] {g g' : ℕ} {σ : R →+* S} {X : AbS R g} {Y : AbS R g'}
  {X' : AbS S g} {Y' : AbS S g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}

theorem sameClass_baseChange (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {φ' : Hom X' Y'}
    (e : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) {L : Y.A.Modules} {N : X.A.Modules} {L' : Y'.A.Modules} {N' : X'.A.Modules}
    (hL : Inv L) (hN : Inv N) (hL' : Inv L') (hN' : Inv N') (h1 : LocallyIsomorphicOnBase Y' (pb gY L) L') (h2 : LocallyIsomorphicOnBase X' (pb gX N) N')
    {c₁ c₂ : ℕ} (h : SameCl X (tp (pb (Hom.m φ) L) c₂) (tp N c₁)) :
    SameCl X' (tp (pb (Hom.m φ') L') c₂) (tp N' c₁) := by
  rw [sc_iff φ' hL' hN']
  have h3 := (sc_iff φ hL hN _ _).1 h
  rw [← mum_pbc_nsmul_pbc_hom hY.pb.w e ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ hL hL').1 h1), ← mum_pbc_nsmul ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ hN hN').1 h2)]
  exact mum_pbc_eq_of_mum_eq hX h3
end

variable {c : Ctx} {B : c.B} {p q : c.P}

theorem orderLinear_reduction {M : c.M B p} {N : c.M B q} {φ₀ : Hom M.u.X N.u.X} {φ' : Hom M.v.X N.v.X}
    (e : Hom.m φ' ≫ N.gv = M.gv ≫ Hom.m φ₀) (h : IsOrderLinearHom M.u.i N.u.i φ₀) : IsOrderLinearHom M.v.i N.v.i φ' := fun b =>
  hom_ext_of_baseChange₂ N.bcv.1 (by
    simp only [Hom.comp_m, Category.assoc]
    calc _ = Hom.m (End.h (M.v.i b)) ≫ M.gv ≫ Hom.m φ₀ := by rw [e]
      _ = M.gv ≫ Hom.m (End.h (M.u.i b)) ≫ Hom.m φ₀ := by rw [← Category.assoc, M.bcv.2.1 b, Category.assoc]
      _ = M.gv ≫ Hom.m φ₀ ≫ Hom.m (End.h (N.u.i b)) := by rw [Lvc.isOrderLinearHom_iff.1 h b]
      _ = (Hom.m φ' ≫ N.gv) ≫ Hom.m (End.h (N.u.i b)) := by rw [e, Category.assoc]
      _ = _ := by rw [Category.assoc, ← N.bcv.2.1 b])

structure IsogenyReductionProps (M : c.M B p) {B' : c.B} (N : c.M B' q) (δ : c.D.G) (m : ℕ) (φ : Hom M.v.X N.v.X) : Prop where
  lin : IsOrderLinearHom M.v.i N.v.i φ
  hasQuasiInverse₂ : HasQuasiInverse φ
  sp : ∀ y, Hom.app φ _ (M.sp (δ • y)) = N.sp (m • y)
  cl : ∀ (e : ℚ) (c₁ c₂ : ℕ), c.D.Sim δ e → 0 < e → 0 < c₂ → (c₁ : ℚ) * e = m ^ 2 * c₂ →
      SameCl M.v.X (tp (pb (Hom.m φ) N.v.L) c₂) (tp M.v.L c₁)
  ord : ∃ j₁, ∀ j ≥ j₁, ∀ d : ℤ, Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d) →
      Ord M.v.X (KernelPrimaryTorsion c.l M.v.i φ j) (qw c.w ^ (d.toNat * c.D.N))

theorem exists_isogenyReductionProps_common_base (oc : OrdCalc) (db : ModelUniquenessDescent) (rc : RelCalc) (hB : B.IsStrictlyHenselianSubring) (M : c.M B p) (N : c.M B q) {δ : c.D.G}
    {m : ℕ} (hr : Rel δ p q) (hm : 0 < m) (hd : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ) :
    ∃ φ, IsogenyReductionProps M N δ m φ := by
  obtain ⟨-, -, -, -, r5, -⟩ := rc c.k c.D c.Ω (c.𝒪.subtype.comp c.s)
  obtain ⟨φ, h1, ⟨ψ, n, hn, hψ⟩, h2, h3⟩ := r5 δ p q m hr hm hd
  obtain ⟨φ₀, e⟩ := desc M N db hB φ
  obtain ⟨ψ₀, e'⟩ := desc N M db hB ψ
  obtain ⟨φ', f⟩ := exists_hom_baseChange₂ M.bcv.1 N.bcv.1 φ₀
  obtain ⟨ψ', f'⟩ := exists_hom_baseChange₂ N.bcv.1 M.bcv.1 ψ₀
  have hlin₀ := oLin_of_oLin_of_comp_eq M N e h1
  have hcomp₀ : Hom.comp ψ₀ φ₀ = n • Hom.id M.u.X := desc_eq M.bc (Or.inr Subtype.val_injective) (by
    rw [← baseChange_nsmul_id_comm M.bc n, ← hψ]
    simp only [Hom.comp_m, Category.assoc]
    rw [e', ← Category.assoc, ← e, Category.assoc])
  have hcomp' : Hom.comp ψ' φ' = n • Hom.id M.v.X := hom_ext_of_baseChange₂ M.bcv.1 (by
    rw [baseChange_nsmul_id_comm M.bcv.1 n, ← hcomp₀]
    simp only [Hom.comp_m, Category.assoc]
    rw [f', ← Category.assoc, f, Category.assoc])
  refine ⟨φ', orderLinear_reduction f hlin₀, ⟨ψ', n, hn, hcomp'⟩, fun y => ?_, fun e₀ c₁ c₂ a1 a2 a3 a4 => ?_, ?_⟩
  · have h4 : Hom.app φ₀ _ (eO M (p.μ.η (δ • y))) = eO N (q.μ.η (m • y)) := by
      rw [← h2]
      exact (pa_hom_app _ _ _ e _).symm
    have h5 := app_eK_sp M N h4
    refine pa_injective N.bcv.1 (RingHom.ext fun _ => rfl) ?_
    refine Eq.trans ?_ h5
    exact pa_hom_app _ _ _ f _
  · have h4 := (sc_iff φ q.inv p.inv _ _).1 (h3 e₀ c₁ c₂ a1 a2 a3 a4)
    have h5 : SameCl M.u.X (tp (pb (Hom.m φ₀) N.u.L) c₂) (tp M.u.L c₁) := by
      rw [sc_iff φ₀ N.u.inv M.u.inv]
      refine mum_eq_of_mum_pbc_eq_of_injective M.bc Subtype.val_injective ?_
      rw [mum_pbc_nsmul_pbc_hom N.bc.pb.w e (pol_loc N), mum_pbc_nsmul (pol_loc M), map_nsmul, smul_comm, smul_comm _ c.t, mumford_nsmul, h4,
        ← mumford_nsmul]
    exact sameClass_baseChange M.bcv.1 N.bcv.1 f N.u.inv M.u.inv N.v.inv M.v.inv N.bcv.2.2 M.bcv.2.2 h5
  · obtain ⟨j₀, hj₀⟩ := (oc c.k c.D c.w c.l).1 n hn
    obtain ⟨e₁, he₁⟩ := ker_count c p q φ δ m hm hd h2
    refine ⟨max j₀ e₁, fun j hj d hv => ?_⟩
    obtain ⟨d₀, ho⟩ := hj₀ j (le_trans (le_max_left _ _) hj) B.O M.u.X N.u.X M.u.i N.u.i φ₀ ψ₀ hlin₀ hcomp₀
    have hoΩ := (oc c.k c.D c.w c.l).2.2.1 B.O c.Ω B.O.subtype M.u.X N.u.X p.X q.X M.gA N.gA M.u.i p.i φ₀ φ j d₀
      M.bc N.bc M.lin e ho
    have hcard := (oc c.k c.D c.w c.l).2.2.2 c.Ω p.X q.X p.i φ j d₀ (Nat.cast_ne_zero.2 c.l.prime.ne_zero) hoΩ
    have hov := (oc c.k c.D c.w c.l).2.2.1 B.O c.κ ((residue c.𝒪).comp B.inc) M.u.X N.u.X M.v.X N.v.X M.gv N.gv M.u.i
      M.v.i φ₀ φ' j d₀ M.bcv.1 N.bcv.1 M.bcv.2.1 f ho
    rw [he₁ j (le_trans (le_max_right _ _) hj) d hv] at hcard
    rw [hcard]
    exact hov

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl IntegralPointsContraction
namespace SpecialisationMapLemmas

theorem ex_inv {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (θ : Hom X Y) [IsIso (Hom.m θ)] :
    ∃ χ : Hom Y X, Hom.m χ = inv (Hom.m θ) := by
  obtain ⟨χ, h, -⟩ := factor_holds R g g g X Y X θ (Hom.id X) ⟨inferInstance, inferInstance, inferInstance⟩
    fun T _ _ x hx => by
      rw [HeckeRelationCalculus.hom_app_id]
      exact Subtype.ext ((cancel_mono (Hom.m θ)).1
        (congrArg Subtype.val (hx.trans (map_zero (Hom.app θ _)).symm)))
  exact ⟨χ, IsIso.eq_inv_of_hom_inv_id (congrArg Hom.m h)⟩

variable {c : Ctx} {B B' B₁ : c.B} {p q : c.P}

theorem isogenyReductionProps_of_match (oc : OrdCalc) {M : c.M B p} {N : c.M B' q} {M₁ : c.M B₁ p} {N₁ : c.M B₁ q} {θ₁ θ₂}
    (h1 : M.Match M₁ (fun _ => True) θ₁) (h2 : N.Match N₁ (fun _ => True) θ₂) {δ : c.D.G} {m : ℕ} {φ'}
    (hP : IsogenyReductionProps M₁ N₁ δ m φ') : ∃ φ, IsogenyReductionProps M N δ m φ := by
  obtain ⟨⟨i1, l1, c1⟩, s1⟩ := h1
  obtain ⟨⟨i2, l2, c2⟩, s2⟩ := h2
  haveI := i1
  haveI := i2
  obtain ⟨χ₁, hχ₁⟩ := ex_inv θ₁
  obtain ⟨χ₂, hχ₂⟩ := ex_inv θ₂
  let φ : Hom M.v.X N.v.X := Hom.comp χ₂ (Hom.comp φ' θ₁)
  have e : Hom.m φ ≫ Hom.m θ₂ = Hom.m θ₁ ≫ Hom.m φ' := by
    simp only [φ, Hom.comp_m, Category.assoc, hχ₂, IsIso.inv_hom_id, Category.comp_id]
  have hχθ : Hom.comp χ₂ θ₂ = Hom.id N.v.X := Hom.ext' (by
    rw [Hom.comp_m, hχ₂, IsIso.hom_inv_id]; rfl)
  have hX : IsBC (RingHom.id c.κ) M₁.v.X M.v.X (Hom.m θ₁) := IsogenyPointLifting.isBaseChange_id_of_isIso₂ θ₁
  have hY : IsBC (RingHom.id c.κ) N₁.v.X N.v.X (Hom.m θ₂) := IsogenyPointLifting.isBaseChange_id_of_isIso₂ θ₂
  have hl1 := Lvc.isOrderLinearHom_iff.1 l1
  have hl2 := Lvc.isOrderLinearHom_iff.1 l2
  have hl3 := Lvc.isOrderLinearHom_iff.1 hP.lin
  refine ⟨φ, ⟨Lvc.isOrderLinearHom_iff.2 fun b => ?_, ?_, fun y => ?_, fun e₀ c₁ c₂ a1 a2 a3 a4 => ?_, ?_⟩⟩
  · rw [← cancel_mono (Hom.m θ₂)]
    simp only [Category.assoc]
    rw [e, hl2 b, ← Category.assoc (Hom.m φ), e, ← Category.assoc, hl1 b, Category.assoc, hl3 b, Category.assoc]
  · obtain ⟨ψ', n, hn, hψ⟩ := hP.hasQuasiInverse₂
    refine ⟨Hom.comp χ₁ (Hom.comp ψ' θ₂), n, hn, Hom.ext' ?_⟩
    have h3 : Hom.m φ' ≫ Hom.m ψ' = Hom.m (n • Hom.id M₁.v.X) := congrArg Hom.m hψ
    have h4 := baseChange_nsmul_id_comm hX n
    simp only [Hom.comp_m]
    rw [hχ₁]
    simp only [Category.assoc]
    rw [← Category.assoc (Hom.m φ), e, Category.assoc, ← Category.assoc (Hom.m φ'), h3, ← Category.assoc, ← h4,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · have h3 : Hom.app φ' _ (Hom.app θ₁ _ (M.sp (δ • y))) = Hom.app θ₂ _ (N.sp (m • y)) := by
      rw [s1 _ trivial, s2 _ trivial]
      exact hP.sp y
    show Hom.app (Hom.comp χ₂ (Hom.comp φ' θ₁)) _ _ = _
    rw [Hom.comp_app, Hom.comp_app, h3, ← Hom.comp_app, hχθ, HeckeRelationCalculus.hom_app_id]
  · exact sameClass_baseChange hX hY e N₁.v.inv M₁.v.inv N.v.inv M.v.inv c2 c1 (hP.cl e₀ c₁ c₂ a1 a2 a3 a4)
  · obtain ⟨j₁, hj₁⟩ := hP.ord
    exact ⟨j₁, fun j hj d hv => (oc c.k c.D c.w c.l).2.2.1 c.κ c.κ (RingHom.id c.κ) M₁.v.X N₁.v.X M.v.X N.v.X
      (Hom.m θ₁) (Hom.m θ₂) M₁.v.i M.v.i φ' φ j _ hX hY hl1 e (hj₁ j hj d hv)⟩

end SpecialisationMapLemmas

theorem isogenyReduction_of (oc : OrdCalc) (db : ModelUniquenessDescent) (rc : RelCalc) : IsogenyReduction := by
  intro c B B' p p' M M' δ m hr hm hd
  obtain ⟨B₁, hSH, h1, h2, -⟩ := (db c).1 B B' ∅
  obtain ⟨M₁, θ₁, hθ₁⟩ := (db c).2.1 B B₁ p M h1
  obtain ⟨N₁, θ₂, hθ₂⟩ := (db c).2.1 B' B₁ p' M' h2
  obtain ⟨φ', hP⟩ := SpecialisationMapLemmas.exists_isogenyReductionProps_common_base oc db rc hSH M₁ N₁ hr hm hd
  obtain ⟨φ, hφ⟩ := SpecialisationMapLemmas.isogenyReductionProps_of_match oc hθ₁ hθ₂ hP
  exact ⟨φ, hφ.lin, hφ.hasQuasiInverse₂, hφ.sp, hφ.cl, hφ.ord⟩

end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem isogenyReduction_of_ordCalc (oc : OrdCalc) : IsogenyReduction :=
  isogenyReduction_of oc modelUniquenessDescent_holds (relCalc_holds rigid_holds₂ isogOf_holds factor_holds (clCalc_of_bcEx bcEx_holds) (rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds)))

end UnitaryShimuraModels
end
end
