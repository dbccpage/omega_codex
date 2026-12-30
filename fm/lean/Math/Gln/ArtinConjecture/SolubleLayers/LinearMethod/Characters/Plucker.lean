import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalModelCover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaussGammaFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PluckerLinearForm
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

variable (A : C.Rec.Ab K 𝒢)

structure IsGalPt (y : Vec.Pt K × Chars 𝒢 ℂ_[p]) (χ : C.Rec.Char p 𝒢) (k : C.Rec.Emb p K → ℤ) : Prop where
  snd : ∀ g, (y.2 g : ℂ_[p]) = χ.toC g
  fst : ∀ x, (y.1.χ x : ℂ_[p]) = χ.toC (A.art x)
  wts : ∀ σ, k (cEmb σ) = integerWeights y.1.χ σ

variable {A} in
theorem IsGalPt.on {y χ k} (h : IsGalPt A y χ k) (u : Kˣ) : (y.1.χ u : ℂ_[p]) = χ.on A.art u := by
  rw [h.fst, C.Rec.Ops.on_unit _ _ u.ne_zero, Units.mk0_val]

namespace PluckerOverconvergence
variable {A} (hs : IsList K s)
include hs

theorem rank : Module.finrank ℚ_[p] K = 2 * a := by
  rw [← C.Rec.card_emb, ← Fintype.card_of_bijective (cEmb_bijective.comp hs.bij)]; simp

variable (F) in
theorem far_pos (S : Vec.Site K E) : ∀ᶠ y in S.far 𝔈 ℂ_[p], Even y.1.n ∧
    ∀ {t χ k e}, IsGalPt A y χ k → A.IsExps 𝔈.toRoots χ k (s t) e → F.PosOn t .one y.1.χ ∧ A.Reg χ := by
  have : ∀ᶠ x in Vec.far 𝔈 K, Even x.n ∧ IsAlg x.χ := Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => ⟨h.even, h.isAlg⟩⟩
  filter_upwards [(far_fst S).eventually this, far_ne S 1, far_ne S A.eps] with y h h1 h2
  refine ⟨h.1, fun {t χ k e} pt ex => ⟨⟨h.2, fun i => ?_⟩, h1 χ pt.snd, h2 χ pt.snd⟩⟩
  obtain ⟨⟨u, j⟩, e⟩ := hs.bij.2 (F.emb (t, i))
  obtain rfl : u = t := (hs.side u j).symm.trans ((congrArg side e).trans (F.side_emb t i))
  rw [← pt.wts, ← e]; exact (ex.2 j).1.trans (zero_add _).ge
end PluckerOverconvergence

variable {A} (hp : 7 ≤ p) (hs : IsList K s) (V : Vec.Vectors F .one) (S : Vec.Site K E) (hS : S.π = A.art)
include hp hs hS

theorem exists_plucker (t : Bool) (g : Fin a → C.Rec.comm K) : ∃ x : E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K), Bdry.IsOver x ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ χ k e, IsGalPt A y χ k → A.IsExps 𝔈.toRoots χ k (s t) e →
      V.u t 1 y.1.n y.1.χ * χ.on A.art p ^ (y.1.n / 2) * E.val (C.Rec.CompletedUnramifiedIntegers p K).subtype x y.2 =
        (∏ i, ((k (C.Rec.emb K (s t i)) - 1).toNat.factorial : ℂ_[p])) * (Matrix.of fun i j => e j (g i)).det := by
  obtain ⟨W⟩ := nonempty_cover F hp hs
  obtain ⟨U⟩ := C.Rec.LF.nonempty_unif p K
  obtain ⟨_, _, ind, -⟩ := W.ind
  obtain ⟨Y, hY⟩ := A.exists_isReciprocityClassMap 𝔈.toRoots U ind
  obtain ⟨ν, int, hν⟩ := hY.split (g ·) fun j => (g j).2
  rw [← forall_and] at hν
  obtain ⟨b, hb⟩ := hY.recip _ _ (W.base t)
  choose r hr using fun α => int (fun _ => .single α) fun _ => C.Rec.iwasawaFunctionRing₂.const_mem (C.Rec.Symb.single_mem _ _ _)
  have := PluckerOverconvergence.complete (C.Rec.CompletedUnramifiedIntegers p K)
  obtain ⟨x, hx, o, H⟩ :=
    PluckerOverconvergence.exists_sum (PluckerOverconvergence.isPoint (C.Rec.CompletedUnramifiedIntegers p K)) (Vec.inc.codRestrict _ fun z => unramifiedQuadratic_integers_le F.le ⟨z, z.2, rfl⟩) (fun _ => rfl) V S t
      fun α => Iwasawa.of _ b * r (W.e α) * ((W.sign t : ℤ) : Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢)
  refine ⟨x, hx, ?_⟩
  filter_upwards [H, PluckerOverconvergence.far_pos (A := A) F hs S] with y H h χ k e pt ex
  obtain ⟨pos, reg⟩ := h.2 pt ex
  have br := W.bracket t _ k pos pt.wts o o
  have rc := (hν χ).1 _ (hb χ k e reg ex)
  rw [(ν χ).map_sub, sub_eq_zero, (hν χ).2 e reg fun i => (ex.2 i).isCocycle] at rc
  replace rc := (Matrix.det_transpose (.of fun i j => e j (g i))).symm.trans rc
  rw [PluckerOverconvergence.ext0_eq pt.on] at br
  generalize (∏ i, ((k (C.Rec.emb K (s t i)) - 1).toNat.factorial : ℂ_[p])) = w at br ⊢
  have sum := (W.e.hasSum_iff.2 ((ν χ).hasSum (C.Rec.Symb.hasSum_single
    (W.G.act ((p : K) ^ (y.1.n / 2)) (w • W.G.F 𝔈.toRoots (C.Rec.emb K ∘ s t) (W.v t) (χ.on A.art) k))))).mul_left (χ.toC b)
  rw [mul_right_comm, (H pos).unique (sum.congr_fun fun α => ?_), rc]
  · simp only [C.Rec.Cover.F, ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [← PluckerOverconvergence.form_act (W.base t) ex.1 (fun i => (ex.2 i).1) (hν χ).1 (pow_ne_zero (y.1.n / 2) (C.Rec.LF.p_ne p K)), map_pow]; ring
  · have : χ.val (r (W.e α)) = _ := congrFun (hr _) χ
    simp only [Function.comp_apply, ContinuousLinearMap.map_smul (ν χ), W.act_p, dilate, br, PluckerOverconvergence.ev_eq _ pt.snd, RingHom.map_mul, map_intCast,
      C.Rec.Char.val_of, this, smul_eq_mul]
    ring

theorem exists_product {d} (hd : IsDet₀ (a := a) A d) (η : ℤ_[p]ˣ) : ∃ δ : Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢, IsUnit δ ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = η → ∀ χ (e : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]), IsGalPt A y χ 1 → (∀ t, A.IsExps 𝔈.toRoots χ 1 (s t) (e t)) →
      IsWedge₀ A d χ (e true) (fun i g => e false i g)
        (χ.val δ * V.u true 1 y.1.n y.1.χ * V.u false 1 y.1.n y.1.χ * χ.on A.art p ^ y.1.n) := by
  obtain ⟨U⟩ := C.Rec.LF.nonempty_unif p K
  have rk := PluckerOverconvergence.rank hs
  obtain ⟨R, hR⟩ := exists_pres_wedge hd rk
  obtain ⟨J, JW, nJ, gam⟩ := PluckerOverconvergence.far_gamma hp F U
  have J0 := norm_pos_iff.1 (nJ ▸ C.Rec.rootDisc_pos)
  have bij : Function.Bijective (C.Rec.emb K ∘ Fin.append (s true) (s false)) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun τ => ?_, by rw [C.Rec.card_emb, rk, Fintype.card_fin, two_mul]⟩
    obtain ⟨⟨_ | _, i⟩, rfl⟩ := (cEmb_bijective.comp hs.bij).2 τ
    exacts [⟨_, congrArg (C.Rec.emb K) (Fin.append_right _ _ i)⟩, ⟨_, congrArg (C.Rec.emb K) (Fin.append_left _ _ i)⟩]
  obtain ⟨δ, m, nδ, H⟩ := A.exists_unit 𝔈.toRoots U R bij (C.Rec.inv_mem_Wf JW) (by rw [← nJ, ← norm_mul, inv_mul_cancel₀ J0, norm_one])
  obtain ⟨_, ⟨δ', rfl⟩, inv⟩ := C.Rec.iwasawaFunctionRing₂.exists_inv m (nδ 1)
  obtain ⟨δ, rfl⟩ := m
  refine ⟨δ, .of_mul_eq_one δ' (sub_eq_zero.1 (C.Rec.Char.val_injective fun χ => ?_)), ?_⟩
  · rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_one, sub_eq_zero]; exact congrFun inv χ
  filter_upwards [(PluckerOverconvergence.far_fst S).eventually (gam.and (V.isScalars.product 1 .one)), PluckerOverconvergence.far_pos (A := A) F hs S] with y ⟨gam, prod⟩ h _ χ e pt ex
  have reg := (h.2 pt (ex true)).2
  obtain ⟨c, w, (val : _ = χ.val δ)⟩ := H χ 1 (Fin.append (e true) (e false)) reg.2
    ⟨(ex true).1, Fin.addCases (fun i => by simpa only [Fin.append_left, Pi.one_apply] using (ex true).2 i)
      fun i => by simpa only [Fin.append_right, Pi.one_apply] using (ex false).2 i⟩
  refine (hR χ _ _ _ reg (fun i => ((ex _).2 i).isCocycle) fun i => ((ex _).2 i).isCocycle).1 (Eq.subst ?_ w)
  have wt σ : integerWeights y.1.χ σ = 1 := (pt.wts σ).symm
  have sz : Vec.size .one y.1.χ = a := by
    have : Weight.one.doubledWeightSize 1 = 1 := rfl
    simp [Vec.size, wt, this, rk]
  replace gam : C.Rec.invGamma _ U (C.Rec.smooth (χ.on A.art) 1) = _ := gam (C.Rec.LF.smoothHom (χ.on A.art) 1) fun u => by
    refine (Units.val_div_eq_div_val (y.1.χ u) (algHom _ u)).trans (congrArg₂ (· / ·) (pt.on u) ?_)
    rw [algHom_apply, C.Rec.algChar, ← cEmb_bijective.prod_comp]; simp only [wt]; rfl
  have sp : C.Rec.LF.smoothHom (χ.on A.art) 1 p = χ.on A.art p / (p : ℂ_[p]) ^ (2 * a) := by
    show χ.on A.art p / C.Rec.algChar (p := p) 1 (p : K) = _
    simp [C.Rec.algChar, rk]
  have p0 := C.Rec.LF.p_ne p ℂ_[p]
  have χ0 := (map_ne_zero (χ.on A.art)).2 (C.Rec.LF.p_ne p K)
  conv_lhs => rw [← mul_one c, ← prod fun t => (h.2 pt (ex t)).1]
  obtain ⟨m, hm⟩ := h.1.two_dvd
  rw [← val, C.Rec.gammaStar, Finset.prod_eq_one (by simp), gam, sp, sz, rk, ← Nat.cast_mul, zpow_natCast, hm, Nat.mul_div_cancel_left _ two_pos,
    MonoidHom.one_apply, Units.val_one, div_pow]
  field_simp; ring

end ArtinSoluble.L.CharacterCase
