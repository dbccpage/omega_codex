import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
open scoped Matrix TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.Kinds
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

section
variable {δ χ : Kˣ →ₜ* Rˣ} {V : ContinuousWeilRep K R ν} {U : ContinuousWeilRep K R n} {φ : Matrix n ν (Per p R)}

theorem twist_twist (U : ContinuousWeilRep K R n) : twist (twist U δ) χ = twist U (δ * χ) := by ext; simp; ring
theorem twist_ofChar : twist (ofChar δ) χ = ofChar (δ * χ) := by ext; simp [mul_comm]

theorem tw_twist (w x) : tw (twist U δ) w x = (δ (recip w) : R) • tw U w x := by ext; simp [tw_apply, Finset.smul_sum, mul_smul]

theorem cob_mul (x : n → Per p R) (s w i) : cob (twist U δ) (x · * s) w i = cob U x w i * s + (cob U x w i + x i) * dd δ w s := by
  have : tw (twist U δ) w (x · * s) i = tw U w x i * (δ (recip w) : R) • w.1 • s := by rw [tw_twist]; simp [tw_apply, Finset.sum_mul]
  simp only [cob_apply, Pi.sub_apply, this, characterCoboundary_apply]; ring

theorem period_twist (h : IsPeriod φ V U) (δ) : IsPeriod φ (twist V δ) (twist U δ) := fun w i k => by
  simp only [twist_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h w i k]

theorem period_map (h : IsPeriod φ V U) {f : R →+* S} (k : IsHom p f) : IsPeriod (φ.map (Per.map k)) (mapRep f k.cont V) (mapRep f k.cont U) :=
  fun w i j => by simpa using congrArg (Per.map k) (h w i j)

theorem period_eig {x} (h : Eig δ x) (U : ContinuousWeilRep K R n) : IsPeriod (.diagonal fun _ => x) (twist U δ) U := fun w i k => by
  rw [Fintype.sum_eq_single i fun j n => by simp [n.symm], Fintype.sum_eq_single k fun j n => by simp [n]]
  simp [h.1, smul_smul, mul_comm]

theorem period_const {X : Matrix n ν R} (h : ∀ w, X * V w = U w * X) : IsPeriod (X.map (algebraMap R (Per p R))) V U := fun w i k => by
  simpa [Matrix.mul_apply, Algebra.smul_def, mul_comm] using congrArg (fun A => algebraMap R (Per p R) (A i k)) (h w)
end

variable [HasQuad K] {t : Bool} (G : Germ K C t) (f : G.R →A[C] C) (W : ContinuousWeilRep K C n) (γ : Kˣ →ₜ* Cˣ)

theorem lin_up : IsLin p (algebraMap C G.R) := fun a => (IsScalarTower.algebraMap_apply ..).symm
theorem hom_up : IsHom p (algebraMap C G.R) := (lin_up G).isHom (continuous_algebraMap _ _)
theorem hom_dn : IsHom p f.toRingHom := (G.isLin f).isHom f.continuous
def up : Per p C →+* Per p G.R := Per.map (hom_up G)
def dn : Per p G.R →+* Per p C := Per.map (hom_dn G f)
def cst : Kˣ →ₜ* G.Rˣ := push (algebraMap C G.R) (continuous_algebraMap _ _) γ
def pt : Kˣ →ₜ* Cˣ := push f.toRingHom f.continuous G.χ

@[simp] theorem pt_algebraMap (a : C) : f (algebraMap C G.R a) = a := f.commutes a
@[simp] theorem cst_apply (u) : (cst G γ u : G.R) = algebraMap C _ (γ u) := rfl
@[simp] theorem pt_apply (u) : (pt G f u : C) = f (G.χ u) := rfl
theorem ev_apply (c : weil K → n → Per p G.R) (w i) : G.ev f c w i = dn G f (c w i) := rfl
@[simp] theorem dn_up (x) : dn G f (up G x) = x := by
  have : ∀ (g : C →+* C) (h : IsHom p g), g = .id C → Per.map h x = x := by rintro _ h rfl; exact Per.map_id ..
  exact (Per.map_map ..).trans (this _ _ (RingHom.ext f.commutes))
@[simp] theorem dn_smul (a : G.R) (x) : dn G f (a • x) = f a • dn G f x := Per.map_smul ..
@[simp] theorem up_smul (a : C) (x) : up G (a • x) = algebraMap C G.R a • up G x := Per.map_smul ..
@[simp] theorem up_algebraMap (a : C) : up G (algebraMap C _ a) = algebraMap G.R _ (algebraMap C G.R a) := Per.map_algebraMap ..
@[simp] theorem up_ell (F : Frame K) (σ) : up G (F.ell C σ) = F.ell G.R σ := map_ell F _ (lin_up G) σ
@[simp] theorem dn_ell (F : Frame K) (σ) : dn G f (F.ell G.R σ) = F.ell C σ := map_ell F _ (G.isLin f) σ
@[simp] theorem const_periodPower (F : Frame K) (k) : up G (lk C F k) = lk G.R F k := by simp [lk]
@[simp] theorem value_periodPower (F : Frame K) (k) : dn G f (lk G.R F k) = lk C F k := by simp [lk]
theorem val_dn (F : Frame K) (σ x) : val F σ (dn G f x) = f (val F σ x) := by
  rw [← fontaineMap_pt_smul_eq_val, dn, ← Per.map_act]; exact fontaineMap_map _ (G.isLin f) _

theorem cst_mul (δ) : cst G (γ * δ) = cst G γ * cst G δ := by ext; simp
theorem cst_inv : cst G γ⁻¹ = (cst G γ)⁻¹ := (MonoidHom.mk' (cst G) (cst_mul G)).map_inv γ
theorem cst_xz (m : Emb p K → ℤ) : cst G (xz C m) = xz G.R m := by ext; rw [cst_apply, xz_apply, xz_apply]; exact lin_up G _
theorem cst_emb (σ : Emb p K) : cst G (emb C σ) = emb G.R σ := by ext; exact lin_up G _
@[simp] theorem centre_χ (u) : G.centre (G.χ u) = 1 := G.one u
theorem fib_centre : G.fib W G.centre = W := by
  ext w : 1; exact (congrArg (· • W w) (centre_χ G (recip w))).trans (one_smul ..)
theorem rep_char : G.rep (ofChar γ) = ofChar (cst G γ * G.χ) := by ext; simp [Germ.rep, mul_comm]
theorem fib_char : G.fib (ofChar γ) f = ofChar (γ * pt G f) := twist_ofChar
theorem rep_twist : G.rep (twist W γ) = twist (G.rep W) (cst G γ) := by ext; simp [Germ.rep]; ring

theorem over_fib : Over f.toRingHom (G.rep W) (G.fib W f) := ⟨hom_dn G f, fun w i j => by simp [Germ.rep, Germ.fib]⟩
theorem over_centre : Over G.centre.toRingHom (G.rep W) W := by simpa only [fib_centre] using over_fib G G.centre W
theorem over_up : Over (algebraMap C G.R) W (mapRep (algebraMap C G.R) (continuous_algebraMap _ _) W) := ⟨hom_up G, fun _ _ _ => rfl⟩
theorem spec : Spec f.toRingHom (cst G γ * G.χ) (γ * pt G f) := ⟨hom_dn G f, fun u => by simp⟩
theorem spec_centre : Spec G.centre.toRingHom (cst G γ * G.χ) γ := ⟨hom_dn G _, fun u => by simp⟩
theorem spec_up : Spec (algebraMap C G.R) γ (cst G γ) := ⟨hom_up G, fun _ => rfl⟩
theorem wt_cst (σ : Emb p K) : wt ⇑(cst G γ * G.χ) σ = algebraMap C _ (wt γ σ) + wt G.χ σ := by
  rw [BlockBundleRank.wt_mul', (spec_up G γ).wt_eq (lin_up G)]

theorem map_cob {f : R →+* S} {U : ContinuousWeilRep K R n} {U'} (h : Over f U U') (x w i) :
    Per.map h.hom (cob U x w i) = cob U' (fun j => Per.map h.hom (x j)) w i := by simp [cob_apply, tw_apply, h.eq]

theorem cob_up {δ : Kˣ →ₜ* G.Rˣ} {U : ContinuousWeilRep K G.R n} (e : ∀ w i j, U w i j = δ (recip w) * algebraMap C G.R (W w i j)) (x : n → Per p C) (s w i) :
    cob U (fun j => up G (x j) * s) w i = up G (cob W x w i) * s + up G (cob W x w i + x i) * dd δ w s := by
  obtain rfl : U = twist (mapRep (algebraMap C G.R) (continuous_algebraMap _ _) W) δ := by ext; exact e ..
  rw [cob_mul, map_add, up, map_cob (over_up G W)]

variable {G W} {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {φ : Matrix n ν (Per p C)}

theorem period_rep (h : IsPeriod φ V U) : IsPeriod (φ.map (up G)) (G.rep V) (G.rep U) := period_twist (period_map h (hom_up G)) _

theorem ev_mulVec (c : weil K → ν → Per p G.R) : G.ev f (fun w => φ.map (up G) *ᵥ c w) = fun w => φ *ᵥ G.ev f c w := by
  ext; simp [ev_apply, Matrix.mulVec, dotProduct]

theorem ev_mem {c} (h : c ∈ Z1 (G.rep U)) : G.ev f c ∈ Z1 (G.fib U f) := (over_fib G f U).mem h
theorem centre_mem {c} (h : c ∈ Z1 (G.rep U)) : G.ev G.centre c ∈ Z1 U := (over_centre G U).mem h
theorem cls_ev {c} (h : c ∈ Z1 (G.rep U)) : cls (G.fib U f) (G.ev f c) = (over_fib G f U).map (cls _ c) := ((over_fib G f U).map_cls h).symm

theorem inPos_mul (h : IsPeriod φ V U) {c} (k : G.InPos V c) : G.InPos U fun w => φ.map (up G) *ᵥ c w :=
  ⟨(period_rep h).mem k.1, fun f m => by
    have P : IsPeriod φ (G.fib V f) (G.fib U f) := period_twist h _
    rw [ev_mulVec, ← P.mul_cls (ev_mem f k.1)]; exact P.mul_pos (k.2 f m)⟩

theorem inPos_sub_cob {c} (k : G.InPos U c) (x) : G.InPos U (c - cob (G.rep U) x) := by
  have m := sub_mem k.1 (cob_mem _ x)
  refine ⟨m, fun f h => ?_⟩
  rw [cls_ev f m, cls_sub k.1 (cob_mem ..), (cls_eq_zero (cob_mem ..)).2 ⟨x, rfl⟩, sub_zero, ← cls_ev f k.1]; exact k.2 f h

theorem inPos_char {c} : G.InPos (ofChar γ) c ↔
    c ∈ Z1 (ofChar (cst G γ * G.χ)) ∧ ∀ f ∈ G.far, (spec G f γ).map (cls _ c) ∈ pos (ofChar (γ * pt G f)) 0 t := by
  rw [Germ.InPos, rep_char]
  refine and_congr_right fun m => forall₂_congr fun f _ => ?_
  rw [fib_char, Spec.map, Over.map_cls _ m]; rfl

theorem lead_ind {o} {P : (weil K → n → Per p G.R) → (weil K → n → Per p C) → Prop}
    (mem : ∀ r, PowerSeries.X ^ o ∣ G.jet r → ∀ y ∈ Z1 (G.rep U), P (r • y) ((G.jet r).coeff o • G.ev G.centre y)) (zero : P 0 0)
    (add : ∀ a b a' b', P a b → P a' b' → P (a + a') (b + b')) : ∀ y v, G.Lead U o y v → P y v := by
  intro y v l
  rw [Germ.Lead, AddSubmonoid.mem_closure] at l
  exact l ⟨⟨{x | P x.1 x.2}, add _ _ _ _⟩, zero⟩ (by rintro _ ⟨r, d, y, m, rfl⟩; exact mem r d y m)

theorem lead_mul (h : IsPeriod φ V U) {o y v} (l : G.Lead V o y v) : G.Lead U o (fun w => φ.map (up G) *ᵥ y w) fun w => φ *ᵥ v w := by
  revert y v
  apply lead_ind
  · intro r d y m
    unfold Germ.Lead
    refine AddSubmonoid.subset_closure ⟨r, d, _, (period_rep h).mem m, ?_⟩
    simp only [ev_mulVec, Pi.smul_apply, Matrix.mulVec_smul]; rfl
  · simp only [Pi.zero_apply, Matrix.mulVec_zero]; unfold Germ.Lead; exact AddSubmonoid.zero_mem _
  · intro _ _ _ _ a b
    simp only [Pi.add_apply, Matrix.mulVec_add]; unfold Germ.Lead at a b ⊢; exact (AddSubmonoid.add_mem _ a b :)

end ArtinAllFields.EF.LocalAtP.Kinds
