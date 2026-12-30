import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.ProPKernel
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble ArtinSoluble.R IsLocalRing Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r14_3a
open ArtinGalois.ReciprocityTheoremAssembly

variable {p : ℕ} [Fact p.Prime]

theorem factor (hE : CompletedLocalRingNormal) (hB : HatBasic) (hF : HatFinite) {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)
    (y : Hat 𝔰.a'.P →+* 𝔰.Φ.𝕂) (hy : 𝔰.Sheet y) (j) (β : HeckeBaseChangeHom₃ (𝓦.Y 𝔰.i' 𝔰.k) (𝓦.X 𝔰.i 𝔰.k j) (𝓦.sm 𝔰.h 𝔰.k))
    (ι : (𝓦.X 𝔰.i 𝔰.k j).T →+* 𝔰.Φ.𝕂)
    (h1 : ι.comp (algebraMap _ _) = (𝔰.Φ.e.comp 𝔰.Φ.σ).comp (toHat _))
    (h2 : ι.comp β.b = y.comp (toHat _)) :
    ∃ (𝔭 : Ideal (𝓦.X 𝔰.i 𝔰.k j).T) (_ : 𝔭.IsPrime) (F : Hat 𝔰.a'.P →+* Hat 𝔭) (Y : Hat 𝔭 →+* 𝔰.Φ.𝕂),
      Function.Injective Y ∧ IsCompleteNoetherianLocal₆ (Hat 𝔭) ∧ IsHatMap β.b 𝔰.a'.P 𝔭 F ∧ Y.comp F = y ∧ 𝔭.comap β.b = 𝔰.a'.P ∧
      (p : (𝓦.X 𝔰.i 𝔰.k j).T) ∈ 𝔭 ∧ IsLocalRing (𝓦.Y 𝔰.i' 𝔰.k).T ∧ IsLocalRing (𝓦.X 𝔰.i 𝔰.k j).T ∧
      IsLocalHom β.b := by
  obtain ⟨hBd, hBic, hBl, hBf, hBi⟩ := (𝓦.X 𝔰.i 𝔰.k j).cover
  obtain ⟨hTd, hTic, hTl, hTf, hTi⟩ := (𝓦.Y 𝔰.i' 𝔰.k).cover
  obtain ⟨hUd, hUic, hUl, hUf, hUi⟩ := (𝓦.Y 𝔰.i 𝔰.k).cover
  have hNB : IsNoetherianRing (𝓦.X 𝔰.i 𝔰.k j).T := Algebra.FiniteType.isNoetherianRing (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (𝓦.X 𝔰.i 𝔰.k j).T
  have hNT : IsNoetherianRing (𝓦.Y 𝔰.i' 𝔰.k).T :=
    Algebra.FiniteType.isNoetherianRing (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (𝓦.Y 𝔰.i' 𝔰.k).T
  obtain ⟨𝔭, h𝔭, F0, Y, hF0, hY1, hY2⟩ := (hF (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (𝓦.X 𝔰.i 𝔰.k j).T
    (und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i))).2 𝔰.Φ.𝕂 ι (𝔰.Φ.e.comp 𝔰.Φ.σ) h1
  have hp : (p : (𝓦.X 𝔰.i 𝔰.k j).T) ∈ 𝔭 := by
    have h : (p : WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) ∈ und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i) := by
      rw [Ideal.mem_comap, map_natCast]; exact p_mem_P (𝓦.ax 𝔰.i 𝔰.k)
    have := hF0.1
    have hu := (hB _ (und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i))).2.2.1
    have h' := mt (isUnit_map_iff F0 _).1 (fun hu0 => (hu _).1 hu0 h)
    rw [hF0.2, map_natCast (algebraMap _ (𝓦.X 𝔰.i 𝔰.k j).T), (hB _ 𝔭).2.2.1, not_not] at h'
    exact h'
  obtain ⟨hdP, -⟩ := hE p (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i) (𝓦.X 𝔰.i 𝔰.k j).T 𝔭 (𝓦.X 𝔰.i 𝔰.k j).cover hp
  have hP := (hB (𝓦.X 𝔰.i 𝔰.k j).T 𝔭).1
  obtain ⟨hPn, hPl, -⟩ := id hP
  have hA := (hB (𝓦.Y 𝔰.i' 𝔰.k).T 𝔰.a'.P).1
  obtain ⟨-, hAl, -⟩ := id hA
  obtain ⟨-, hQl, -⟩ := (hB (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i))).1
  obtain ⟨-, hQl', -⟩ := (hB (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (und 𝔰.a'.P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i'))).1
  obtain ⟨σ0, -, hσu, hσi, -⟩ := ArtinGaloisProofs.CompleteFrameUniqueness.sigma_factsC hE hB hF (p := p) (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.Y 𝔰.i 𝔰.k).cover (p_mem_P (𝓦.ax 𝔰.i 𝔰.k))
  have hφ : Function.Injective (𝔰.Φ.e.comp 𝔰.Φ.σ) := by
    rw [hσu _ 𝔰.Φ.hσ, RingHom.coe_comp]; exact 𝔰.Φ.inj.comp hσi
  have hF0f : F0.Finite := ((hF _ (𝓦.X 𝔰.i 𝔰.k j).T _).1 𝔭 F0 hF0).1
  have hYi : Function.Injective Y := by
    let := F0.toAlgebra
    have : Algebra.IsIntegral (Hat (und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i))) (Hat 𝔭) := ⟨hF0f.to_isIntegral⟩
    rw [RingHom.injective_iff_ker_eq_bot]
    refine CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := Hat (und (𝓦.ax 𝔰.i 𝔰.k).P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i))) ?_
    rw [RingHom.algebraMap_toAlgebra, RingHom.comap_ker, hY2, ← RingHom.injective_iff_ker_eq_bot]
    exact hφ
  obtain ⟨hfin', hgen, -⟩ := (hF (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (𝓦.Y 𝔰.i' 𝔰.k).T
    (und 𝔰.a'.P (𝓦.cf 𝔰.k).O (𝓦.m 𝔰.i'))).1 𝔰.a'.P 𝔰.σ' 𝔰.hσ'
  have him : ∀ x, y x ∈ Y.range := by
    have : Subring.closure (Set.range 𝔰.σ' ∪ Set.range (toHat 𝔰.a'.P)) ≤ Y.range.comap y := by
      rw [Subring.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨F0 (𝔰.sh x), ?_⟩
        exact (congrArg (fun f => f (𝔰.sh x)) hY2).trans (congrArg (fun f => f x) hy.1).symm
      · refine ⟨toHat 𝔭 (β.b t), ?_⟩
        exact (congrArg (fun f => f (β.b t)) hY1).trans (congrArg (fun f => f t) h2)
    intro x
    exact this (hgen ▸ Subring.mem_top x)
  let F : Hat 𝔰.a'.P →+* Hat 𝔭 :=
    (RingEquiv.ofBijective Y.rangeRestrict ⟨fun a b h => hYi (congrArg Subtype.val h),
      Y.rangeRestrict_surjective⟩).symm.toRingHom.comp (y.codRestrict Y.range him)
  have hYF : ∀ x, Y (F x) = y x := fun x =>
    congrArg Subtype.val (RingEquiv.apply_symm_apply (RingEquiv.ofBijective Y.rangeRestrict ⟨fun a b h =>
      hYi (congrArg Subtype.val h), Y.rangeRestrict_surjective⟩) ((y.codRestrict Y.range him) x))
  have hFσ : F.comp 𝔰.σ' = F0.comp 𝔰.sh := RingHom.ext fun x => hYi <| by
    rw [RingHom.comp_apply, hYF]
    exact (congrArg (fun f => f x) hy.1).trans (congrArg (fun f => f (𝔰.sh x)) hY2).symm
  have hFh : ∀ t, F (toHat _ t) = toHat 𝔭 (β.b t) := fun t => hYi <| by
    rw [hYF]
    exact ((congrArg (fun f => f (β.b t)) hY1).trans (congrArg (fun f => f t) h2)).symm
  have : IsLocalHom F0 := hF0.1
  have : IsLocalHom 𝔰.sh := 𝔰.hsh.1
  have hFl : IsLocalHom F := local_over 𝔰.σ' hfin'.to_isIntegral F (hFσ ▸ RingHom.isLocalHom_comp F0 𝔰.sh)
  have hu := (hB (𝓦.Y 𝔰.i' 𝔰.k).T 𝔰.a'.P).2.2.1
  have hu' := (hB (𝓦.X 𝔰.i 𝔰.k j).T 𝔭).2.2.1
  have hovr : 𝔭.comap β.b = 𝔰.a'.P := by
    ext t
    rw [Ideal.mem_comap, ← not_iff_not, ← hu, ← hu', ← hFh, isUnit_map_iff]
  have hsm : IsLocalHom (𝓦.sm 𝔰.h 𝔰.k).toRingHom := by
    have : IsLocalHom (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (𝓦.Y 𝔰.i' 𝔰.k).T) := local_of_integral hTi
    have : IsLocalHom ((𝓦.ax 𝔰.i 𝔰.k).ax.comp (𝓦.bc 𝔰.h 𝔰.k).b) := by
      rw [← 𝔰.pull.1]; exact 𝔰.a'.loc
    have : IsLocalHom (𝓦.bc 𝔰.h 𝔰.k).b := isLocalHom_of_comp _ (𝓦.ax 𝔰.i 𝔰.k).ax
    refine ⟨fun s hs => ?_⟩
    refine (isUnit_map_iff (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) (𝓦.Y 𝔰.i' 𝔰.k).T) s).1
      ((isUnit_map_iff (𝓦.bc 𝔰.h 𝔰.k).b _).1 ?_)
    rw [(𝓦.bc 𝔰.h 𝔰.k).hb]
    exact hs.map _
  have hβ : IsLocalHom β.b := by
    refine local_over (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) _) (algebraMap_isIntegral_iff.2 inferInstance) β.b ?_
    have : IsLocalHom (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) (𝓦.X 𝔰.i 𝔰.k j).T) := local_of_integral hBi
    rw [show β.b.comp (algebraMap _ _) = (algebraMap _ (𝓦.X 𝔰.i 𝔰.k j).T).comp (𝓦.sm 𝔰.h 𝔰.k).toRingHom from RingHom.ext β.hb]
    exact RingHom.isLocalHom_comp _ _
  exact ⟨𝔭, h𝔭, F, Y, hYi, hP, ⟨hFl, hFh⟩, RingHom.ext hYF, hovr, hp, hTl, hBl, hβ⟩

theorem step1 (hA : Alg) {𝓦 : FamilySystem p} (hL : 𝓦.Laws) (𝔰 : CyclicExtensionSetting 𝓦) (hX : 𝔰.UniquePolarisedExtension) : 𝔰.Step1 := by
  intro y hy hun j β ι hd
  obtain ⟨-, hE, hB, hF, -⟩ := hA
  obtain ⟨-, -, h1, h2, hlev, -⟩ := hd
  obtain ⟨𝔭, h𝔭, F, Y, hYi, hP, hFm, hYF, hovr, hp, hTl, hBl, hβ⟩ :=
    factor hE hB hF 𝔰 y hy j β ι h1 h2
  set D := 𝓦.D 𝔰.i with hD
  set D' := 𝓦.D 𝔰.i' with hD'
  have he : Ext D D' := hL.ext 𝔰.h
  have : IsLocalHom F := hFm.1
  have hFγ : ∀ a, F (𝔰.γh a) = F a := fun a => hYi <| by
    rw [show Y (F (𝔰.γh a)) = y (𝔰.γh a) from congrArg (fun f => f (𝔰.γh a)) hYF,
      show Y (F a) = y a from congrArg (fun f => f a) hYF]
    exact congrArg (fun f => f a) hy.2
  let I := Ideal.span (Set.range fun a => 𝔰.γh a - a)
  have hIF : I ≤ RingHom.ker F := Ideal.span_le.2 <| by
    rintro _ ⟨a, rfl⟩
    simp [RingHom.mem_ker, hFγ]
  obtain ⟨-, hPl, -⟩ := id hP
  have hI : I ≠ ⊤ := fun h => RingHom.ker_ne_top F (top_le_iff.1 (h ▸ hIF))
  have hNT : IsNoetherianRing (𝓦.Y 𝔰.i' 𝔰.k).T := by
    obtain ⟨-, -, -, hTf, -⟩ := (𝓦.Y 𝔰.i' 𝔰.k).cover
    exact Algebra.FiniteType.isNoetherianRing (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i')) _
  obtain ⟨hDc, hml⟩ := completeNoetherianLocal_quotient hB hF (hB (𝓦.Y 𝔰.i' 𝔰.k).T 𝔰.a'.P).1 hI
  obtain ⟨rD, hrD, -⟩ := hX _ hDc (Ideal.Quotient.mk I) hml
    (RingHom.ext fun a => Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.2 (Ideal.subset_span ⟨a, rfl⟩))
  let Fb : Hat 𝔰.a'.P ⧸ I →+* Hat 𝔭 := Ideal.Quotient.lift I F fun a ha => hIF ha
  have hFb : IsLocalHom Fb := ⟨fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((isUnit_map_iff F a).1 hx).map _⟩
  let r : MatRep D.GK (ZMod p) (Hat 𝔭) := MatRep.map rD Fb
  have hK : D'.K.toSubgroup ≤ D.K.toSubgroup := fun g hg => ((mem_K' he).1 hg).1
  have hres : ∀ (g : D.GK) (g' : D'.GK), (g : 𝔾 p) = g' → r g = (𝔰.r' g').map F := fun g g' e => by
    show (rD g).map Fb = _
    rw [hrD.res g g' e]
    exact Matrix.map_map
  have hz : Place.IsFixed 𝔰.z ∧ 𝔰.z ∉ pPlaces p := 𝔰.spl.1
  have hunr' : ∀ (g : D.GK) (w : Place p), w ∉ D'.pR → (g : 𝔾 p) ∈ w.I → (g : 𝔾 p) ∈ D'.K → r g = 1 := by
    intro g w hw hI hg
    rw [hres g ⟨g, hg⟩ rfl, 𝔰.hr'.rep.unr ⟨g, hg⟩ ⟨w, hw, hI⟩, Matrix.map_one _ (map_zero F) (map_one F)]
  have hpR : D'.pR = D.pR := by simp [Setting.pR, he.R]
  have hzR : 𝔰.z ∉ D'.pR := by
    rw [hpR]
    rintro (h | h)
    · exact hz.2 h
    · exact (D.R_deep _ h).1 hz.1
  have hKF : ∀ g : D.GK, 𝔰.C.π ⟨g, D.K_le_F g.2⟩ = 1 → (g : 𝔾 p) ∈ D'.K := fun g h =>
    (mem_K' he).2 ⟨g.2, (𝔰.cuts.2 ⟨g, D.K_le_F g.2⟩).2 h⟩
  have hrτ : r 𝔰.τ = 1 := by
    obtain ⟨x, hx⟩ : ∃ x : Matrix (ZMod p) (ZMod p) (Hat 𝔰.a'.P), x.map (Ideal.Quotient.mk I) = rD 𝔰.τ :=
      ⟨(rD 𝔰.τ).map (Function.surjInv Ideal.Quotient.mk_surjective),
        Matrix.ext fun a b => Function.surjInv_eq Ideal.Quotient.mk_surjective _⟩
    have h := hun rD hrD x hx
    show (rD 𝔰.τ).map Fb = 1
    rw [← hx]
    refine Matrix.ext fun a b => hYi ?_
    have := congrFun (congrFun h a) b
    simp only [Matrix.map_apply] at this ⊢
    rw [show Y (Fb (Ideal.Quotient.mk I (x a b))) = y (x a b) from congrArg (fun f => f (x a b)) hYF, this]
    simp [Matrix.one_apply, apply_ite Y]
  have hz1 : ∀ g : D.GK, (g : 𝔾 p) ∈ 𝔰.z.I → r g = 1 := by
    intro g hg
    obtain ⟨l, hl⟩ : ∃ l : ℕ, 𝔰.C.π ⟨g, D.K_le_F g.2⟩ = (Multiplicative.ofAdd 1) ^ l :=
      have : NeZero (p ^ 𝔰.n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      ⟨(Multiplicative.toAdd (𝔰.C.π ⟨g, D.K_le_F g.2⟩)).val, Multiplicative.toAdd.injective <| by simp⟩
    have h0 : r (g * (𝔰.τ ^ l)⁻¹) = 1 := by
      refine hunr' _ 𝔰.z hzR ?_ (hKF _ ?_)
      · exact mul_mem hg (inv_mem (pow_mem 𝔰.tau.1.1 l))
      · show 𝔰.C.π (⟨g, D.K_le_F g.2⟩ * (⟨𝔰.τ, D.K_le_F 𝔰.τ.2⟩ ^ l)⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hl, 𝔰.gen, mul_inv_cancel]
    calc r g = r (g * (𝔰.τ ^ l)⁻¹) * r (𝔰.τ ^ l) := by rw [← map_mul, inv_mul_cancel_right]
      _ = 1 := by rw [h0, map_pow, hrτ, one_pow, one_mul]
  have hsp : Spans r := spans_map F (Subgroup.inclusion hK) r 𝔰.r' 𝔰.hr'.spans fun x => hres _ x rfl
  have hcK : ∀ g : D.GK, D.c * g * D.c⁻¹ ∈ D.K := fun g => D.K_galois.conj_mem D.c D.c_mem_F g g.2
  have hcK' : ∀ g : D.GK, D.c⁻¹ * g * D.c ∈ D.K := fun g => by
    simpa using D.K_galois.conj_mem D.c⁻¹ (inv_mem D.c_mem_F) g g.2
  let σ : D.GK ≃* D.GK :=
    { toFun := fun g => ⟨_, hcK g⟩
      invFun := fun g => ⟨_, hcK' g⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun g => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have polarization_condition : ∀ g, (r (σ g)).trace = (r g⁻¹).trace := fun g => by
    show ((rD (σ g)).map Fb).trace = ((rD g⁻¹).map Fb).trace
    rw [← AddMonoidHom.map_trace Fb, ← AddMonoidHom.map_trace Fb, hrD.pol g (σ g) rfl]
  have hz2 : ∀ g : D.GK, (g : 𝔾 p) ∈ (D.c • 𝔰.z).I → r g = 1 := fun g hg => by
    have h : r (σ.symm g) = 1 := hz1 _ (Place.mem_I_smul.1 hg)
    simpa using kernel_pol r hsp σ polarization_condition h
  refine ⟨{
    pos := 𝔰.pos
    ext₀ := ext_refl D
    ext := he
    cuts := 𝔰.cuts
    hK₀ := le_rfl
    hK := hK
    β := β
    lev := fun w hw => ⟨(𝓦.X 𝔰.i 𝔰.k j).lev_tame w hw, hlev w hw⟩
    𝔭 := 𝔭
    prime := h𝔭
    ovr := hovr
    F := F
    hF := hFm
    r := r
    rep := ⟨fun hu => h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu), ?cont, ?unr⟩
    triv := ?triv
    det := ?det
    red := ?red }, rfl, fun g hg => hg.elim (hz1 g) (hz2 g)⟩
  case cont =>
    have : CompactSpace D.K.toSubgroup := compact _
    refine cont_of_open _ (inclusion_openEmb hK) r fun a b => ?_
    have e : (fun h => r (Subgroup.inclusion hK h) a b) = fun h => F (𝔰.r' h a b) :=
      funext fun h => by rw [hres _ h rfl]; rfl
    rw [e]
    exact isCont_semi β.b F (fun t => hFm.2 t) (𝔰.hr'.rep.cont a b)
  case unr =>
    rintro g ⟨w, hw, hI⟩
    have hu : 𝔰.C.Unr w := by
      by_contra hnu
      refine hw (.inr ⟨?_, hnu⟩)
      by_contra ht
      refine hnu (𝔰.unr w ?_)
      rintro ⟨a, -, rfl⟩
      refine ht ⟨?_, ?_⟩
      · simpa [Place.IsFixed, Place.char_smul] using hz.1
      · simpa [pPlaces, Place.char_smul] using hz.2
    refine hunr' g w ?_ hI (hKF g (hu ⟨g, D.K_le_F g.2⟩ hI))
    rw [hpR]; exact fun h => hw (.inl h)
  case triv =>
    intro g hg
    have h' : (g : 𝔾 p) ∈ D'.N := N_le he 𝔰.C 𝔰.cuts hg
    have h'' : (g : 𝔾 p) ∈ D'.K := D'.Kω_le_K (proPKer_le D'.Kω.isOpen h')
    rw [hres g ⟨g, h''⟩ rfl, 𝔰.hr'.triv ⟨g, h''⟩ (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left h')),
      Matrix.map_one _ (map_zero F) (map_one F)]
  case det =>
    intro g
    rw [hres _ g rfl, charpolyRev_map]
    have h := congrArg (fun d => d.poly g) 𝔰.hr'.det
    simp only [Det.of_poly, Det.map_poly] at h
    rw [h, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun t => hFm.2 t
  case red =>
    intro g hg a b
    have := map_nonunit Fb (hrD.red g hg a b)
    convert this using 1
    simp [r, Matrix.sub_apply, Matrix.one_apply, apply_ite Fb]

end ArtinGaloisProofs.r14_3a

theorem ArtinGalois.ReciprocityTheoremAssembly.r14_3a_holds : ArtinGalois.ReciprocityTheoremAssembly.R14_3a := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.R14_3a
  intro hA p hp 𝓦 hL 𝔰 hX
  exact ArtinGaloisProofs.r14_3a.step1 hA hL 𝔰 hX
