import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part04
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.ResidueFieldMap
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ po)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {n : ℕ}

theorem finite_quot_out_congr {α : Type} {r r' : α → α → Prop} (h : r = r') (p : α → Prop) (f : {c : Quot r | p (Quot.out c)}.Finite) :
    {c : Quot r' | p (Quot.out c)}.Finite := by subst h; exact f

theorem exists_coset_equiv_out_inv_eq (V : P ka K) (Δ : Subgroup (GL (Fin n) K)) :
    ∃ e : GL (Fin n) K ⧸ Δ ≃ cG ka (⊤ : Subgroup (GL (Fin n) K)) ⧸ (cG ka Δ).subgroupOf (cG ka ⊤), ∀ c, ∃ δ ∈ cG ka Δ,
      (((Quotient.out (e c))⁻¹ : cG ka (⊤ : Subgroup (GL (Fin n) K))) : Fam ka K n) = δ * cst (Quotient.out c)⁻¹ := by
  let f : GL (Fin n) K ≃ cG ka (⊤ : Subgroup (GL (Fin n) K)) :=
    ⟨fun γ => ⟨cst γ, (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩⟩, fun x => x.1 V, fun _ => rfl, fun ⟨x, hx⟩ => by
      obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
      rfl⟩
  refine ⟨Quotient.congr f fun a b => ?_, fun c => ?_⟩
  · rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, mem_constSubgroup_iff]
    refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨γ, h, q⟩ => ?_⟩
    have : γ = a⁻¹ * b := congrFun q V
    exact this ▸ h
  · obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul ((cG ka Δ).subgroupOf (cG ka ⊤)) (f (Quotient.out c))
    refine ⟨_, inv_mem (Subgroup.mem_subgroupOf.1 ν.2), ?_⟩
    conv_lhs => rw [← Quotient.out_eq c, Quotient.congr_mk]
    refine (congrArg (fun x : cG ka (⊤ : Subgroup (GL (Fin n) K)) => ((x⁻¹ : cG ka (⊤ : Subgroup (GL (Fin n) K))) : Fam ka K n)) hν).trans ?_
    rw [mul_inv_rev]
    rfl

theorem au_top_po {N : B.HDiv ka K} {κ : Fam ka K n → Om} (hκ : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ n K) N κ) (hc : ∀ γ (g : Fam ka K n), IsAdelicFamily g → IsAdelicFamily (cst γ * g)) :
    IsLeftRightInvariantOfLevel ⊤ N (PoincareSeries₄ κ) := by
  refine ⟨hκ.1, fun g hg δ _ h hh => ?_⟩
  unfold PoincareSeries₄
  rw [← finsum_comp_equiv (MulAction.toPerm δ)]
  refine finsum_congr fun c => ?_
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ n K) (δ • Quotient.out c)
  rw [MulAction.Quotient.mk_smul_out, smul_eq_mul] at hν
  rw [MulAction.toPerm_apply, hν, ← hκ.2 _ (hc _ g hg) _ (inv_mem ν.2) h hh]
  congr 1
  funext V
  simp only [Pi.mul_apply, cst]; group

theorem unfolding_of_parts : G0 → UnipotentGroupFacts → WhittakerFunctionUniqueness₂ → DoubleCosetMass.MassUnfolding → WhittakerMirabolicProperty → UnipotentQuotientVolume → CuspFormsFiniteSupport → PoincareSeriesUnfolding := by
  intro g0 na wu uf wm vo fs ka K Om _ _ _ _ gen K0 om ψ k fr
  obtain ⟨c, hc, vo⟩ := vo ka K Om gen K0 om ψ k fr
  refine ⟨c, hc, fun pi N d φ W κ hpi hφ hw hκ hfin => ?_⟩
  have := fr.2.2.1
  obtain ⟨V⟩ : Nonempty (P ka K) := PadicSections.G.ResidueLiftLayer.nonempty_place_of_isFunField₃ fr.2.1
  obtain ⟨ga, gc, gN⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  obtain ⟨-, nc, -⟩ := na ka K Om gen K0 om ψ k fr
  have hN := hφ.1
  obtain ⟨gJ, -, gS, gI⟩ := gN N hN
  have k1 : IsInPrincipalCongruenceLevel N (1 : Fam ka K (k + 1)) := (gJ 1).1 (one_mem _)
  have cA : ∀ γ (g : Fam ka K (k + 1)), IsAdelicFamily g → IsAdelicFamily (cst γ * g) := fun γ g hg => by
    have a := (ga _ _ (gc γ).1 (ga _ _ (gc 1).1 hg).1).1
    rwa [show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul, inv_inv] at a
  have kA : ∀ h : Fam ka K (k + 1), IsInPrincipalCongruenceLevel N h → IsAdelicFamily h := fun h hh => Set.finite_empty.subset fun V hV => hV (hh V).1
  have aφ : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨hN, fun g hg γ _ h hh => by rw [hφ.2.2.1 _ h (cA γ g hg) hh, hφ.2.1 g hg]⟩
  have κr : ∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → κ (g * h) = κ g := fun g h hg hh => by
    have : κ (1 * g * h) = κ g := hκ.1.2 _ hg 1 (one_mem _) h hh
    rwa [one_mul] at this
  have aκ : IsLeftRightInvariantOfLevel (UpperUnitriangularSubgroup₂ (k + 1) K) N κ := ⟨hN, fun g hg γ hγ h hh => by
    rw [κr _ h (cA γ g hg) hh, ← hκ.2 _ g (nc γ hγ).1 hg, (nc γ hγ).2, one_mul]⟩
  have Wr : ∀ h, IsInPrincipalCongruenceLevel N h → ∀ g, W (g * h) = W g := fun h hh g => by
    have w := wu ka K Om gen K0 om ψ k fr
    have a := (w φ W _ _ hw).2.1 (-1) ((w φ W φ W hw).2.2 h (kA h hh))
    have b := congrFun ((w _ _ φ W a).1 fun x hx => by simp [hφ.2.2.1 x h hx hh]) g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at b
    linear_combination b
  have cc : ∀ γ (g h : Fam ka K (k + 1)), IsInPrincipalCongruenceLevel N h → (IsAdelicFamily (cst γ * g * h) ∧ IsDeg (cst γ * g * h) d ↔ IsAdelicFamily g ∧ IsDeg g d) := fun γ g h hh => by
    have a := (gI d (fun _ => (1 : Om)) ⟨hN, fun _ _ _ _ _ _ => rfl⟩).1 g _ ((mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩) h ((gJ h).2 hh)
    unfold cut at a
    split_ifs at a with p q q
    · exact iff_of_true p q
    · exact absurd a one_ne_zero
    · exact absurd a zero_ne_one
    · exact iff_of_false p q
  have c1 : ∀ γ (g : Fam ka K (k + 1)), (IsAdelicFamily (cst γ * g) ∧ IsDeg (cst γ * g) d ↔ IsAdelicFamily g ∧ IsDeg g d) := fun γ g => by
    simpa only [mul_one] using cc γ g 1 k1
  have iv : IsBiInvariant₂ (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup (k + 1) N) (cut d (κ * φ)) := by
    intro g x hx h hh
    obtain ⟨γ, hγ, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
    replace hh := (gJ h).1 hh
    refine if_ctx_congr (cc _ g h hh) (fun hg => ?_) fun _ => rfl
    rw [Pi.mul_apply, Pi.mul_apply, aκ.2 g hg.1 γ hγ h hh, aφ.2 g hg.1 γ trivial h hh]
  obtain ⟨e, he⟩ := exists_coset_equiv_out_inv_eq V (UpperUnitriangularSubgroup₂ (k + 1) K)
  have ev : ∀ g c, cut d (κ * φ) (((Quotient.out (e c))⁻¹ : cG ka (⊤ : Subgroup (GL (Fin (k + 1)) K))) * g) =
      κ (cst (Quotient.out c)⁻¹ * g) * cut d φ g := fun g c => by
    obtain ⟨δ, hδ, q⟩ := he c
    have a := iv (cst (Quotient.out c)⁻¹ * g) δ hδ 1 (one_mem _)
    rw [q, mul_assoc, ← mul_one (δ * _), a]
    unfold cut
    rw [mul_ite, mul_zero]
    refine if_ctx_congr (c1 _ g) (fun hg => ?_) fun _ => rfl
    rw [Pi.mul_apply, hφ.2.1 g hg.1]
  obtain ⟨u1, u2, -⟩ := uf _ Om (cG ka ⊤) (AdelicCongruenceSubgroup (k + 1) N) (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K))
    (Subgroup.closure_mono (Set.image_mono (Set.subset_univ _))) _ iv fun g hg => (gS g (ite_ne_right_iff.1 hg).1.1).1
  have F : HasFiniteDoubleCosetSupport (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (AdelicCongruenceSubgroup (k + 1) N) (cut d (κ * φ)) := by
    refine u1.2 ⟨(finite_quot_out_congr ?_ (fun g => IsAdelicFamily g ∧ IsDeg g d ∧ ∃ φ : Fam ka K (k + 1) → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0)
      (fs ka K Om gen K0 om ψ (k + 1) fr N d)).subset ?_, fun g => ?_⟩
    · funext g g'
      refine propext ⟨fun ⟨γ, h, hh, q⟩ => ⟨_, (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩, h, (gJ h).2 hh, q⟩, fun ⟨x, hx, h, hh, q⟩ => ?_⟩
      obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
      exact ⟨γ, h, (gJ h).1 hh, q⟩
    · rintro x ⟨y, hy, q⟩
      obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hy
      obtain ⟨a, b⟩ := ite_ne_right_iff.1 q
      replace a := (c1 _ _).1 a
      exact ⟨a.1, a.2, φ, hφ, hφ.2.1 _ a.1 γ ▸ right_ne_zero_of_mul b⟩
    · refine Set.Finite.of_preimage ?_ e.surjective
      by_cases hg : IsAdelicFamily g
      · exact (hfin g hg).subset fun c hc => left_ne_zero_of_mul ((ev g c).symm.trans_ne hc)
      · exact Set.finite_empty.subset fun c hc => hg (ite_ne_right_iff.1 (right_ne_zero_of_mul ((ev g c).symm.trans_ne hc))).1.1
  have pe : po (cG ka ⊤) (cG ka (UpperUnitriangularSubgroup₂ (k + 1) K)) (cut d (κ * φ)) = cut d (PoincareSeries₄ κ * φ) := by
    funext g
    unfold po
    rw [← finsum_comp_equiv e, finsum_congr (ev g), ← finsum_mul]
    unfold cut
    rw [mul_ite, mul_zero]
    rfl
  obtain ⟨w1, w2⟩ := wm ka K Om gen K0 om ψ k fr N d φ W κ ⟨hN, fun g hg γ _ => aφ.2 g hg γ trivial⟩ hw hκ F
  obtain ⟨v1, v2⟩ := vo pi N d (κ * W) hpi ⟨hN, fun g hg γ hγ h hh => by
      rw [Pi.mul_apply, Pi.mul_apply, hκ.1.2 g hg γ hγ h hh, Wr h hh, Subgroup.mem_bot.1 hγ, show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul]⟩
    fun u g hu hg => by rw [Pi.mul_apply, Pi.mul_apply, hw.1 u g hu hg, ← hκ.2 u g hu hg]; ring
  refine ⟨v1.1 w1, ?_⟩
  rw [← v2 w1, ← w2, ← (u2 F).2, pe]
  refine (gI d _ ⟨hN, fun g hg γ _ h hh => ?_⟩).2
  rw [Pi.mul_apply, Pi.mul_apply, (au_top_po aκ cA).2 g hg γ trivial h hh, aφ.2 g hg γ trivial h hh]
end PadicSections.G.FunctionFieldLanglands.B2
