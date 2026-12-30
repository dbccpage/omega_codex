import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.KernelClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.NeatStabilisers
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.Norm
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Function
attribute [-simp] coe_units_inv MonoidAlgebra.of_apply
variable {p n q : ℕ} [hp : Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {θ τ : Chr q K}

theorem exists_theta (X : Side p K) (fin : S.Finite) (hτ : IsRetr p S τ) : ∃ θ : Chr q K, IsTheta S θ ∧ (∀ h : GA K 1, θ h.det = τ (part S (X.cls h))) ∧
    ∀ ζ : Kˣ, IsPrimitiveRoot ζ.val p → θ (rankOneInvolution X (princ ζ)) ≠ 1 := by
  obtain ⟨σ, one, gen⟩ := hτ.root
  have pw (k : ℕ) : τ (part S (princ (σ ^ k))) = .ofAdd (k : ZMod q) := by rw [map_pow, map_pow, map_pow, gen, ← ofAdd_nsmul]; simp
  have dv (k) (e : τ (part S (princ (σ ^ k))) = 1) : q ∣ k := (ZMod.natCast_eq_zero_iff _ _).1 ((pw k).symm.trans e)
  have prim : IsPrimitiveRoot σ q := ⟨one, fun k e => dv k (by simp [e])⟩
  refine ⟨(τ.comp (part S)).comp (rankOneInvolution X), ⟨fin, hτ.smooth.comp_continuous ((continuous_mix X.P).comp (continuous_inv.prodMk continuous_id)),
    fun h => congrArg τ (idele_ext fun v => by by_cases m : v ∈ S <;> simp [m]), fun g => ⟨rankOneInvolution X (princ (σ ^ g.toAdd.val)), fun v _ => ?_, ?_⟩⟩,
    fun h => by simp only [MonoidHom.comp_apply, flip_det], fun ζ h e => ?_⟩
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne q), ← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, pow_right_comm, one]; simp
  · simp only [MonoidHom.comp_apply, flip_flip_eq_self, pw]; simp
  rw [IsPrimitiveRoot.coe_units_iff] at h
  obtain ⟨k, -, rfl⟩ := prim.eq_pow_of_mem_rootsOfUnity (ξ := ζ) ((h.pow_eq_one_iff_dvd q).2 (hτ.pow.elim fun _ e => e ▸ dvd_pow_self _ (by simp)))
  simp only [MonoidHom.comp_apply, flip_flip_eq_self] at e
  exact h.ne_one hp.1.one_lt ((prim.pow_eq_one_iff_dvd k).2 (dv k e))

theorem sum_triv {G I 𝒜 ι : Type} [Group G] {𝔉 : Fib G I} {D α} {good : Set 𝒜} {f} (h : 𝔉.IsFam D α good f) {a₀} (g₀ : a₀ ∈ good) {T : Finset ι} {a : ι → 𝒜} {r : ι → R}
    (z : ∑ i ∈ T, r i = 0) (g : ∀ i, r i ≠ 0 → a i ∈ good) : (fun t => ∑ i ∈ T, f [a i] t • r i) ∈ triv R D (stab α [a₀]) h.valid := by
  rw [show (fun t => ∑ i ∈ T, f [a i] t • r i) = ∑ i ∈ T, fun t => (f [a i] t - f [a₀] t) • r i by ext; simp [sub_mul, ← Finset.mul_sum, z]]
  refine sum_mem fun i _ => ?_
  by_cases e : r i = 0
  · simp only [e, smul_zero]; exact zero_mem _
  have gd : ∀ x ∈ [a₀, a i], x ∈ good := by simp [g₀, g i e]
  have s := (h.per _ gd).toSup
  refine ⟨_, (s.smul (r i)).le fun γ => by simp +contextual [Fn.mem_stab], fun t => ?_⟩
  rw [(s.lf h.valid).del_smul, Fn.del]
  split_ifs with k
  · rw [h.closed _ gd t k.1 k.2]; simp [ArtinSoluble.Z.K.cob_cons]
  have this (x) (m : x ∈ good) : f [x] t = 0 := by_contra fun ne => k (((h.per [x] (by simpa)).supp t ne).imp (by rintro l rfl; simp at l) And.right)
  simp [this _ g₀, this _ (g i e)]

variable [Algebra ℤ_[p] R] {X : Side p K} {c : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R} {H : Hyp n R X S}

theorem kernel_cyc (ch : (p : R) = 0) (h : X.IsKernel c) : X.IsKernel fun s U => algebraMap R (Cyc R q) (c s U) := by
  refine ⟨⟨funext fun _ => by rw [h.nil]; exact map_zero _, fun s a U V x y z => by simp only [h.dist s a U V x y z, map_add],
    fun s U a t z => by rw [h.supp s U a t z, map_zero], ?_⟩, fun s l => funext fun _ => by rw [h.deg s l]; exact map_zero _,
    fun s U a t => by rw [← ArtinSoluble.Z.K.map_cob, h.closed s U a t, map_zero]⟩
  rintro _ ⟨γ, rfl⟩ s U a t
  rw [← h.sym _ ⟨γ, rfl⟩ s U a t]
  simp only [orientation_eq_one ch, orientation_eq_one (natCast_p_cyc_eq_zero (q := q) ch), one_mul]

theorem pole (ok : H.Ok 1) (ch : (p : R) = 0) (hτ : IsRetr p S τ) (hc : X.IsKernel c) (cl : IsClassFn S la) (kill : KillsJ S la) :
    Htpy R 0 (norm R q (H.red τ ∅) ∘ X.zeta S c la _ ∘ inc (H.high 1 .univ) _) 0 := by
  have := ok.lev.finite.fintype
  have Z := Side.isStdZ ok.lev ok.nil hc cl
  have fam := (X.isFund (n + 1) (n + 1)).1
  have p1 := per_one ch hτ.pow.choose_spec
  have g₀ := X.coset_good (N := n + 1) isOpen_cong le_rfl 1
  obtain ⟨θ, hθ, eθ, root⟩ := exists_theta X ok.lev.finite hτ
  obtain ⟨E, s, F⟩ := hθ.exists_frame p n
  obtain ⟨σ, spec, mem⟩ := exists_deck p n R hθ
  obtain ⟨ν, hν, ν_of⟩ := exists_norm H ch hθ eθ ∅
  let _ := MulAction.compHom (GA K (n + 1) ⧸ lat p (n + 1) S) (X.emb (N := n + 1))
  have P := isPairing σ ch H hθ eθ spec mem ok (per_sq p1)
  have pl := isPull Z ch hθ
  have v : ((H.ext q).high (univ R τ) ∅).Valid := BorelIwasawa.valid_sys X
  have cy := X.isCocycle_push (g := dimX K (n + 1)) v (kernel_cyc ch hc)
  have st (g : GA K (n + 1) × GA K (n + 1)) (κ) (m : κ ∈ schwartzFunctions₂ R (space p n S θ)) : (fun z => κ (g • z)) ∈ schwartzFunctions₂ R _ := IsSch.precomp m (Homeomorph.smul g).isClosedEmbedding
  simp only [comp_def, norm, p1, hν]
  refine P.htpy (Ψ := base n R X S) rfl (fun γ => st _) pl fam (fun _ => rfl) (fun m => .single m 1)
    (fun γ m => (Finsupp.equivMapDomain_single (MulAction.toPerm (X.emb γ)) m 1).symm) (ρ₁ := rep₁ n R S θ X)
    (fun γ => LinearMap.ext fun κ => funext fun z => congrArg (fun g : GA K (n + 1) × GA K (n + 1) => κ (g • z)) (show (X.emb γ, X.emb 1)⁻¹ = (X.emb γ⁻¹, 1) by simp))
    (fun k gt => (Fn.exactAt_iff fam.valid fun γ => st (X.emb γ⁻¹, 1)).2 fun x a b => F.bounds X hθ root ch g₀ gt.le a b fun e => (gt.ne' e).elim) (fun j b => ?_)
    (fun b w => ?_) _ (cy.isHom P.valid v) (ν.comp (X.zeta S c la _ ∘ₗ inc (H.high 1 .univ) _).toAddMonoidHom) fun s f hf => ?_
  · have gd (z : space p n S θ) (ne : kk X la b z ≠ 0) : ∀ x ∈ [ll X j z], x ∈ X.good := by simpa using (pl.lat j b trivial z ne).1
    have su (t) (ne : Pl.coef (X.fund (n + 1) (n + 1)) (ll (θ := θ) X) (kk X la b) [j] t ≠ 0) : t.length = dimX K (n + 1) + 1 ∧ _ :=
      (Pl.coef_ne ne).elim fun z h => (fam.per _ (gd z h.1)).supp t h.2
    have hx : Fn.IsCh (fib K (n + 1) (n + 1)) (rep₁ n R S θ X) (schwartzFunctions₂ R _) (dimX K (n + 1) + 1) (Pl.coef (X.fund (n + 1) (n + 1)) (ll X) (kk X la b) [j]) := by
      obtain ⟨_, T, fin⟩ := Pl.fin_pair (s := [j]) (b := b) pl fam trivial (List.Subset.refl _)
      refine ⟨⟨su, T, fun t ne => (Pl.coef_ne ne).elim fun z h => (fin z t h.1 h.2).imp fun _ k => ⟨trivial, k.2⟩⟩, fun t => ?_, fun γ t => ?_⟩
      · obtain _ | ⟨i, t⟩ := t
        · rw [not_not.1 (mt (su []) (by simp))]; exact zero_mem _
        · exact (Fn.mem_sub.1 (Pl.coef_sub (s := [j]) (b := b) (t := i :: t) (r := [(i, j)]) pl fam trivial (List.Subset.refl _) (by constructor <;> simp)).1).1
      have := Pl.coef_act (s := [j]) (b := b) pl fam trivial (List.Subset.refl _) (γ, 1) t
      rw [pl.base.ρ_one, pl.base.list_one] at this
      rw [this]
      generalize Pl.coef (X.fund (n + 1) (n + 1)) (ll (θ := θ) X) (kk X la b) [j] t = κ
      exact funext fun z => congrArg (fun g : GA K (n + 1) × GA K (n + 1) => κ (g • z)) (show (X.emb γ, X.emb 1)⁻¹ = (X.emb γ⁻¹, 1) by simp)
    refine ((hx.homol fam.valid (fun γ => st (X.emb γ⁻¹, 1)) .zero).2 ((F.bounds X hθ root ch g₀ le_rfl hx (fun t => funext fun z => ?_) fun _ h ne z => ?_).imp
      fun w h => ⟨h.1, fun t => by rw [zero_add, h.2]⟩)).imp fun y e => by rw [e, Fn.chainOfFun_zero, zero_add]
    · rw [(hx.sup.lf fam.valid).del_apply]
      by_cases e : kk X la b z = 0
      · simp [Pl.coef, e]
      have du := (X.isFund (n + 1) (n + 1)).dual _ (pl.lat j b trivial z e).1
      exact ((du.1.toSup.lf fam.valid).del_smul (kk X la b z) t).trans (by rw [Fn.del_eq_zero.2 du.closed]; simp)
    · simp only [Lines.δ_apply, Pl.coef, List.map_singleton, mul_smul_comm]
      exact sum_triv fam g₀ ((E.δ_apply h z).symm.trans (F.kill b Z ch kill h ne z)) fun T ne => (pl.lat j b trivial _ (right_ne_zero_of_mul ne)).1
  · rw [show per R q 0 = MonoidAlgebra.of R _ (.ofAdd 1) - 1 from pow_one _, map_sub, Representation.asAlgebraHom_of, map_one σ.asAlgebraHom, LinearMap.sub_apply, deck_smul_kk_eq b Z hθ spec]
    exact sub_self _
  have im : (H.high 1 .univ).IsMap (H.high 1 ∅) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id,
    fun s _ f _ z a m => z a fun F sh => (m F (by simpa)).imp_right (.imp_right fun h => ⟨h.1, fun T k => Or.imp_right (by simp) (h.2 T k)⟩)⟩
  let cut (m : GA K (n + 1) ⧸ lat p (n + 1) S) : (H.high 1 ∅).sub s := ⟨_, Lat.cut_mem hf m.out⟩
  have ap (m) (x : GA K (n + 1)) : (cut m).1 x = if m = (x : GA K (n + 1) ⧸ lat p (n + 1) S) then f x else 0 := by simp only [cut, ← QuotientGroup.eq, QuotientGroup.out_eq']
  obtain ⟨T, hT⟩ := Lat.finite hf
  have su : support cut ⊆ T := support_subset_iff'.2 fun m no => Subtype.ext (funext fun x => (ap m x).trans (ite_eq_right_iff.2 fun e => by_contra fun ne => no (e ▸ hT x ne)))
  have sum := (ν.comp (X.zeta S c la _ ∘ₗ ((H.high 1 ∅).isCo_of.lin s).lm).toAddMonoidHom).map_finsum (T.finite_toSet.subset su)
  rw [show ∑ᶠ m, cut m = ⟨f, hf⟩ from Subtype.ext (funext fun x => by
    simp only [finsum_eq_sum_of_support_subset _ su, Submodule.coe_sum, Finset.sum_apply, ap, Finset.sum_ite_eq']
    exact ite_eq_left_iff.2 fun no => (not_not.1 (mt (hT x) no)).symm)] at sum
  refine (congrArg (fun x => ν (X.zeta S c la _ x)) ((im.map_of hf).trans (congrArg (Sys.of _ · f) s.map_id))).trans (sum.trans (finsum_congr fun m => ?_))
  have sp : X.IsSupp S (X.allow S (step n H.𝓘 ∅)) := X.isSupp_allow ok.lev
  have pl' := (Z.isTransfer (π := X.ind S H.π 1) subset_rfl sp).isPull
  have empty (s) : c s ∅ = 0 := (hc.dist s trivial).empty
  refine (congrArg ν ((Z.isCo (.sys (X.ind S H.π 1) _ sp) (Sys.isCo_of _)).1.desc_of (s := s) (cut m).2)).trans ?_
  rw [Side.zetaCo, Side.transfer, pl'.map_pull fam (s := s) (cut m).2 ν fun r => (congrArg _ (funext fun _ => integ_zero (empty _))).trans Sys.of_zero]
  refine .trans (congrArg (Fib.pull _ _ _ _ _ · (X.zetaKernel S _ _ la (cut m).1)) s.map_id.symm) (Fib.pull_eq_of_coef id fun u le t r o => ?_)
  have m₁ := (Pl.coef_sub (s := s) pl' fam (cut m).2 le o).1
  have m₂ := P.sub m f hf _ (Fn.mem_sub.1 (Pl.coef_sub (b := .single m 1) pl fam trivial le o).1).1 r
  refine .trans ?_ (cy.1.cap_of P.valid v m₂).symm
  simp only [Prod.map_id, List.map_id, cup]
  refine (ν_of _ _ (integ_section_mem_of_mem_tests (hc.dist _ trivial) m₁ fun _ _ => trivial)).trans (congrArg _ (funext fun a => ?_))
  refine (integ_mapₛₗ (hc.dist _ trivial) (isSch_section_of_mem_tests m₁ a) (nrm q R • H.upW q)).symm.trans (congrArg (integ _) (funext fun y => ?_))
  exact (pair_zetaKernel Z hθ spec (fun ℓ => X.fund (n + 1) (n + 1) (u.map ℓ) t) H (flat ch hθ.fin hf) m hf (a, y)).symm

end ArtinAllFields.Zeta.Pol
