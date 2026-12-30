import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.Reduction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.LeadingForm
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
open Lines IsLocalRing MvPowerSeries
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ B k₁ k σ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [IsDomain Λ]
  {S : Lev D.K} [CommRing B] [CA.IsCNL B] [Field k₁] [Field k] [Algebra B k₁] [Finite σ]

scoped instance : CA.IsCNL (MvPowerSeries σ B) := {}

theorem isRep_series {R : Type} [CommRing R] [Algebra (MvPowerSeries σ B) R] {ρ : MatRep D.GK (ZMod p) B} {Z} (h : ρ.IsRep B Z)
    (f : k₁ →+* R) (hf : ∀ a, algebraMap (MvPowerSeries σ B) R (.C a) = f (algebraMap _ _ a)) :
    ((ρ.base k₁).map f).IsRep (MvPowerSeries σ B) Z := by
  have : IsLocalHom (MvPowerSeries.C : B →+* MvPowerSeries σ B) := ⟨fun a => by simp [isUnit_iff_constantCoeff]⟩
  convert (h.localHom (MvPowerSeries.C (σ := σ))).base R using 1
  exact MonoidHom.ext fun g => Matrix.ext fun i j => (hf _).symm

theorem line_series {ν : Type} [Fintype ν] [DecidableEq ν] {M : Matrix ν ν k₁} {ℓ} (h : IsLineMat 1 M ℓ 0 0) (a b : σ) :
    IsLineMat ((1 + X a : MvPowerSeries σ k₁) • 1) ((1 + X b : MvPowerSeries σ k₁) • M.map MvPowerSeries.C)
      (MvPowerSeries.C ∘ ℓ) (X a) (-X b) := by
  obtain ⟨e, he, u⟩ := h.exists_unit
  refine ⟨by simp [Matrix.vecMul_smul], by simp [Matrix.vecMul_smul, (h.map (MvPowerSeries.C (σ := σ))).vecMul_φ], MvPowerSeries.C ∘ e,
    by rw [← RingHom.map_dotProduct, he, map_one], ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
  convert u using 1
  ext i j; simp [Matrix.vecMulVec_apply, Matrix.one_apply]

theorem leads_of [Algebra (MvPowerSeries σ B) k] (e : MvPowerSeries σ k₁ →+* k)
    (he : ∀ a, algebraMap (MvPowerSeries σ B) k a = e (map (algebraMap _ _) a)) {ρ : MatRep D.GK (ZMod p) B} (hρ : ρ.IsRep B D.pR)
    {θ : Sys D Λ} {x : 𝔸 D.B Λ S →+* k}
    (H : ∀ (τ : Type) [Fintype τ] (T : Lev D.K) (h : S.S ⊆ T.S), D.IsLarge T.S → D.CStable T.S → ∀ g : τ → D.GK,
      AreTame T (fun i => g i) → (∀ i, chi x (g i) = 1) → ∃ y : 𝔸 D.B Λ T →+* MvPowerSeries (σ ⊕ τ) k₁,
      Based (MvPowerSeries (σ ⊕ τ) B) y ∧ (∀ a, e (kill _ _ _ (y a)) = x (lower D.B h a)) ∧
      (∀ i, ∃ c, y (univ D.B Λ T (g i)) = .C c * (1 + X (.inr i))) ∧
      Divides (MvPowerSeries (σ ⊕ τ) B) (tw y θ.b ((ρ.base k₁).map MvPowerSeries.C)) T.S (half D.K (ZMod p)) (y (θ.Θ T))) :
    Leads (MvPowerSeries σ B) θ x ((ρ.base k₁).map (e.comp MvPowerSeries.C)) := by
  intro ι _ _ Q ℓ Z T le eT N L hT cT tame reg sep d hd
  have mI (i) : ↑(inK D.K.toSubgroup (Q i).τ) ∈ (Q i).w.I := by rw [inK_of_mem (L.deep i).isTau.1.2]; exact (L.deep i).isTau.1.1
  let g : ι ⊕ ι → D.GK := Sum.elim (fun i => inK D.K (Q i).τ) fun i => inK D.K (Q i).φ
  have g1 : ∀ i, chi x (g i) = 1 := Sum.rec (fun i => chi_inertia x (L.not_mem i) (mI i)) L.through
  obtain ⟨y, base, hy, yg, dv⟩ := H _ T le hT cT g (by
    convert tame using 1
    exact funext (Sum.rec (fun i => congrArg Subtype.val (inK_of_mem (L.deep i).isTau.1.2))
      fun i => congrArg Subtype.val (inK_of_mem (L.deep i).isFrob.1))) g1
  have yu (a) : e (kill _ _ _ (y (univ D.B Λ T a))) = chi x a := by rw [hy, Fix.push_univ]; rfl
  replace yg (i) : y (univ D.B Λ T (g i)) = 1 + X (.inr i) := by
    obtain ⟨c, a⟩ := yg i
    have : c = 1 := (e.comp MvPowerSeries.C).injective (by simpa [a, g1] using yu (g i))
    simp [a, this]
  have yτ (i) : y (univ D.B Λ T (inK D.K (Q i).τ)) = _ := yg (.inl i)
  have yφ (i) : y (univ D.B Λ T (inK D.K (Q i).φ)) = _ := yg (.inr i)
  let A := MvPowerSeries (σ ⊕ ι ⊕ ι) B
  let _ : Algebra A k := ((algebraMap (MvPowerSeries σ B) k).comp (kill _ _ _)).toAlgebra
  let f : MvPowerSeries (σ ⊕ ι ⊕ ι) k₁ →ₐ[A] k := ⟨e.comp (kill _ _ _), fun a => (congrArg e (kill_map _ a)).trans (he _).symm⟩
  have hf (a) : f a = e (kill _ _ _ a) := rfl
  have rep := base.isRep (isRep_series (σ := σ ⊕ ι ⊕ ι) (hρ.mono (ArtinSoluble.R.Nine.pR_subset_of_isGoodModulus hT.toIsGoodModulus))
    (MvPowerSeries.C (σ := σ ⊕ ι ⊕ ι) (R := k₁)) fun a => map_C _ a) θ.b
  have eW : (tw y θ.b ((ρ.base k₁).map MvPowerSeries.C)).map f.toRingHom = tw x θ.b ((ρ.base k₁).map (e.comp MvPowerSeries.C)) :=
    MonoidHom.ext fun a => Matrix.ext fun i j => by
      change e (kill _ _ _ ((D.branch _ θ.b a).1 * y (univ D.B Λ T a) * MvPowerSeries.C _)) = _
      rw [map_mul, map_mul, map_mul, map_mul, yu, D.map_branch, D.map_branch, kill_C]; rfl
  have ex (i) : ∃ l, IsLineMat 1 (ρ.base k₁ (inK D.K (Q i).φ)) l 0 0 := by
    rw [line_iff, ← simple_map (e.comp MvPowerSeries.C).injective, ← Amitsur.charpolyRev_map]
    exact line_iff.1 ⟨_, L.line i⟩
  choose l hl using ex
  have reg' : Regular (K := D.K) A (tw x θ.b ((ρ.base k₁).map (e.comp MvPowerSeries.C))) Z := by
    refine ⟨reg.odd, reg.complex, reg.level, reg.tame, ⟨rep.p_mem, eW ▸ (rep.map f).cont, reg.rep.unr⟩, reg.spans, ?_⟩
    let _ : Algebra A (MvPowerSeries σ B) := (kill _ _ _).toAlgebra
    have : IsScalarTower A (MvPowerSeries σ B) k := .of_algebraMap_eq' rfl
    have : IsLocalHom (algebraMap A (MvPowerSeries σ B)) := inferInstanceAs (IsLocalHom (kill _ _ _))
    have := reg.inv
    rwa [MatRep.tate, epsChar_extend (A := A) rep.p_mem] at this
  have L' : Lined θ x ((ρ.base k₁).map (e.comp MvPowerSeries.C)) Q fun i => f ∘ MvPowerSeries.C ∘ l i :=
    ⟨L.toThrough, fun i => by simpa [Function.comp_def, hf] using (hl i).map (e.comp MvPowerSeries.C)⟩
  obtain ⟨-, s, m⟩ := reg'.forms_congr N L'.tw (kill B σ (ι ⊕ ι)) (.id k) (fun _ => rfl) (fun _ => rfl) L.tw
  have key := Divides.mem_forms (K := D.K) (S := Z) (Q := Q) (ℓ := fun i => MvPowerSeries.C ∘ l i) (d := d) (A := A)
    (W := tw y θ.b ((ρ.base k₁).map MvPowerSeries.C)) (Θ := y (θ.Θ T)) (by rwa [← eT]) (by rwa [← eT]) N
    (X := fun i => X (.inr (.inl i))) (Y := fun i => -X (.inr (.inr i))) (fun i => by
      convert line_series (hl i) (.inr (.inl i) : σ ⊕ ι ⊕ ι) (.inr (.inr i)) using 1
      · rw [tw_apply, yτ, branch_inertia _ (mI i)]
        simp [hρ.unr _ ⟨_, fun a => L.not_mem i (ArtinSoluble.R.Nine.pR_subset_of_isGoodModulus L.level a), mI i⟩]
      · rw [tw_apply, yφ, L.branch' (y.comp (algebraMap Λ _))]; simp) f (by simp [hf]) fun c h J => by rw [hf, kill_free h, map_zero]
  rw [eW] at key
  refine (key reg' (s.1 sep) ?_).imp_right (m d).2
  simpa only [map_sub, map_one, yτ, yφ, add_sub_cancel_left, sub_add_cancel_left] using hd.push y f.toRingHom hy

theorem chi_congr {x : 𝔸 D.B Λ S →+* k} {y : 𝔸 D.B Λ S →+* k₁} (e : RingHom.ker x = RingHom.ker y) (g) : chi x g = 1 ↔ chi y g = 1 := by
  have := SetLike.ext_iff.1 e ((univ D.B Λ S g).1 - 1)
  simp only [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  rwa [Units.ext_iff, Units.ext_iff]

theorem wide_congr {x : 𝔸 D.B Λ S →+* k} {y : 𝔸 D.B Λ S →+* k₁} (e : RingHom.ker x = RingHom.ker y) {γ} (h : IsWide y γ) : IsWide x γ := by
  cases h
  constructor <;> first | assumption | (simp only [Ne, chi_congr e, e]; assumption)

theorem det_series [Algebra (MvPowerSeries σ B) k] {e : MvPowerSeries σ k₁ →+* k} (inj : Function.Injective e)
    (he : ∀ a, algebraMap (MvPowerSeries σ B) k a = e (map (algebraMap _ _) a)) (hp : (p : MvPowerSeries σ B) ∈ maximalIdeal _)
    (f : ℤ_[p] →+* B) (r : MatRep D.GK (ZMod p) k₁) {x : 𝔸 D.B Λ S →+* k} {g c z} (b) (h : x (univ D.B Λ S g) = e (.C c * z))
    (h1 : z.constantCoeff = 1) (n : z ≠ 1) : (1 - tw x b (r.map (e.comp MvPowerSeries.C)) g).det ≠ 0 ∧
      (1 - (tw x b (r.map (e.comp MvPowerSeries.C))).tate (MvPowerSeries σ B) g⁻¹).det ≠ 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ k₁, tw x b (r.map (e.comp MvPowerSeries.C)) g = e z • M.map (e.comp MvPowerSeries.C) :=
    ⟨((D.branch k₁ b g).1 * c) • r g, by rw [tw_apply, h]; ext; simp; ring⟩
  rw [MatRep.tate, MatRep.twist_apply, MatRep.dual_apply, inv_inv, hM, epsChar_eq hp (MvPowerSeries.C.comp f), he]
  refine ⟨det_ne_zero h1 n inj M, ?_⟩
  convert det_ne_zero h1 n inj (algebraMap B k₁ (f (eps p (g⁻¹ : D.GK))) • M.transpose) using 3
  ext; simp [-algebraMap_smul]; ring

end ArtinSoluble.L.Rep.CharacterDeformation
