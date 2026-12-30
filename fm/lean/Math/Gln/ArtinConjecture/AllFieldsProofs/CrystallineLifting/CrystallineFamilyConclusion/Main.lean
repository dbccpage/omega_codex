import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PointDescent
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

def ptDown {E : PField p} {X N : Dom E} (G : X →+* N) (hG : IsMap G) (n : N.Pt) : X.Pt where
  f := n.f.comp G
  lin a := by rw [RingHom.comp_apply, hG.lin, n.lin]
  le a := n.le _
  lt a ha := n.lt _ fun h => ha (hG.loc.map_nonunit a h)

theorem isMap_comp {E : PField p} {A B D : Dom E} {f : A →+* B} {g : B →+* D} (hg : IsMap g) (hf : IsMap f) :
    IsMap (g.comp f) :=
  haveI := hf.loc
  haveI := hg.loc
  ⟨fun a => by rw [RingHom.comp_apply, hf.lin, hg.lin], RingHom.isLocalHom_comp g f⟩

theorem isLift_push {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {E : PField p} {X N : Dom E}
    {ρ : G → Mat n X} (h : IsLift ρ) {f : X →+* N} (hf : IsMap f) : IsLift fun s => (ρ s).map f :=
  haveI := hf.loc
  IsLift.map h f hf.loc

theorem natCast_nonunit {E : PField p} (N : Dom E) {w₁ : ℕ} (hw₁ : p ∣ w₁) : ¬ IsUnit (w₁ : N) := by
  intro h
  obtain ⟨c, rfl⟩ := hw₁
  rw [Nat.cast_mul] at h
  have hp : IsUnit (p : N) := isUnit_of_mul_isUnit_left h
  have hp' : IsUnit (p : IntegerSubring₂ E) := N.loc.map_nonunit _ (by rw [map_natCast]; exact hp)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hp'
  have h1 := congrArg (fun x : IntegerSubring₂ E => ‖(x : PadicAlgCl p)‖) hu
  simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_one, norm_mul, norm_one] at h1
  have hlt : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  nlinarith [u.2.2, norm_nonneg (u : PadicAlgCl p), norm_nonneg (p : PadicAlgCl p)]

theorem prod_unscale {K : Type} [Field K] {N : ℕ} (c : K) (hc : c ≠ 0) (α δ : Fin N → K)
    (h : ∏ i, (Polynomial.X - Polynomial.C (c * α i)) = ∏ i, (Polynomial.X - Polynomial.C (δ i))) :
    ∏ i, (Polynomial.X - Polynomial.C (α i)) = ∏ i, (Polynomial.X - Polynomial.C (δ i * c⁻¹)) := by
  have key : ∀ g : Fin N → K, (∏ i, (Polynomial.X - Polynomial.C (g i))).roots = Finset.univ.val.map g := fun g => by
    rw [Finset.prod_eq_multiset_prod, show Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C (g i)) =
      (Finset.univ.val.map g).map (fun a => Polynomial.X - Polynomial.C a) by rw [Multiset.map_map]; rfl]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  have h2 := congrArg Polynomial.roots h
  rw [key, key] at h2
  have h3 := congrArg (fun s : Multiset K => ((s.map (· * c⁻¹)).map fun a => Polynomial.X - Polynomial.C a).prod) h2
  simp only [Multiset.map_map, Function.comp_def] at h3
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  convert h3 using 4 with i
  field_simp

theorem roots_ne_zero {𝒦 : PField p} {n : ℕ} {V : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)}
    {α : Fin (n + 1) → PadicAlgCl p} (h : Roots 𝒦 V α) (i : Fin (n + 1)) : α i ≠ 0 := by
  obtain ⟨A, hA, hP⟩ := h
  intro hi
  have h0 : A.charpoly.eval 0 = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hd : A.det = 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, h0, mul_zero]
  have hu := (Matrix.isUnit_iff_isUnit_det A).1 ((EichlerShimuraIwahori.laws_holds p).unit _ _ _ _ A hA)
  rw [hd] at hu
  exact not_isUnit_zero hu

theorem mark_zpow {E : PField p} {N : Dom E} (a : N) (t : ℤ) :
    ∃ (j : ℕ) (b : N), ∀ n : N.Pt, (p : PadicAlgCl p) ^ j * (n.f a * (p : PadicAlgCl p) ^ t) = n.f b := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(-t).toNat, a * (p : N) ^ (t + (-t).toNat).toNat, fun n => ?_⟩
  rw [map_mul, map_pow, map_natCast, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hp0, ← zpow_natCast]
  congr 2
  omega

theorem main : ST.splittingComponentIsFamily (p := p) := by
  intro C 𝒦 _ w₁ hw₁ I _ E X ρX hX P k hP Z ι θ hι hθ hClosurePoints Y fY hfY hYpts N h₀ γ hh₀ hsplit hγ0 hlift
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hG : ∀ u, IsMap (h₀.comp ((fY u).comp ι)) := fun u => isMap_comp hh₀ (isMap_comp (hfY u) hι)
  have hpt : ∀ (n : N.Pt) u,
      pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n = pt ρX (ptDown _ (hG u) n) :=
    fun n u => pt_map ρX _ n _ rfl
  have hroots : ∀ (n : N.Pt) u, Roots 𝒦 (pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n)
      fun i => n.f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ)) := by
    intro n u
    rw [hpt n u]
    obtain ⟨α, ⟨A, hA, hAP⟩, hPα⟩ := hP.2.2 (ptDown _ (hG u) n)
    refine ⟨A, hA, hAP.trans ?_⟩
    have h1 : P.map (ptDown _ (hG u) n).f = ∏ i, (Polynomial.X - Polynomial.C (n.f (γ u i))) := by
      show P.map (n.f.comp _) = _
      rw [← Polynomial.map_map, hsplit u, Polynomial.map_prod]
      simp
    have h2 := prod_unscale _ (pow_ne_zero k hp0) α (fun i => n.f (γ u i)) (hPα.symm.trans h1)
    simp only [zpow_neg, zpow_natCast]
    exact h2
  have hlift' : ∀ u, IsLift fun s => (ρX s).map (h₀.comp ((fY u).comp ι)) := fun u => isLift_push hX.lift (hG u)
  refine ⟨hlift', ⟨natCast_nonunit N hw₁, hlift', ?_⟩,
    fun n u => ⟨by rw [hpt n u]; exact hX.crys _, hroots n u⟩, rfl, ?_⟩
  · intro u i
    unfold rootMarks Dom.IsMark
    split_ifs with h
    · refine ⟨fun n => mul_ne_zero (roots_ne_zero (hroots n u) ⟨i.val + 1, h⟩) (zpow_ne_zero _ hp0), ?_⟩
      simp only [mul_assoc, ← zpow_add₀ hp0]
      exact mark_zpow _ _
    · refine ⟨fun n => mul_ne_zero (roots_ne_zero (hroots n u) 0) (zpow_ne_zero _ hp0), ?_⟩
      simp only [mul_assoc, ← zpow_add₀ hp0]
      exact mark_zpow _ _
  · intro x α hα
    choose β hβ i₀ hi₀ using hα
    choose z hzx hzθ using fun u => hClosurePoints (x u) (β u) (hβ u) (i₀ u)
    obtain ⟨y, hy⟩ := hYpts z
    obtain ⟨n, hn⟩ := hlift y
    have hnx : ∀ u, n.f.comp (h₀.comp ((fY u).comp ι)) = (x u).f := fun u => by
      rw [← RingHom.comp_assoc, hn, ← RingHom.comp_assoc, hy u, hzx u]
    have hptx : ∀ u, pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n = pt ρX (x u) :=
      fun u => pt_map ρX _ n _ (hnx u)
    refine ⟨n, hptx, fun u => ⟨fun i => n.f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ)), ?_, ?_, ?_, ?_⟩⟩
    · rw [← hptx u]; exact hroots n u
    · show n.f (γ u 0) * _ = _
      rw [hγ0 u]
      show (n.f.comp h₀) (fY u θ) * _ = _
      rw [hn]
      show (y.f.comp (fY u)) θ * _ = _
      rw [hy u, hzθ u, hi₀ u, zpow_neg, zpow_natCast]
      field_simp
    · simp only [rootMarks]
      rw [dif_neg (by simp [Fin.last, Const.N])]
    · intro i h
      simp only [rootMarks]
      rw [dif_pos h]

end ArtinAllFieldsProofs.PointDescent
