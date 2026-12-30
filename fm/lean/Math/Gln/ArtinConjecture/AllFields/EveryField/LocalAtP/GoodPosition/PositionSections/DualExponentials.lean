import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.RankOneCocycles
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.FarTwists
open scoped Matrix TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.Kinds
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {V : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C} {Y : Matrix n' n C} {δ γ η : Kˣ →ₜ* Cˣ} {σ : Emb p K}
  {m : Emb p K → ℤ} {k : Emb p K → ℕ}

theorem exact_map (s : IsShortExactSequence V U U' X Y) {A : Type} [CommRing A] (f : C →+* A) : Function.Exact (X.map f).mulVec (Y.map f).mulVec := by
  obtain ⟨M, h⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s.surj
  have z : Y * (1 - M * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, h]
  choose L e using fun j => (s.exact ((1 - M * Y : Matrix n n C) · j)).1 (funext fun i => congrFun₂ z i j)
  have e : X * (Matrix.of L)ᵀ = 1 - M * Y := Matrix.ext fun i j => congrFun (e j) i
  have z : Y * X = 0 := Matrix.ext_iff_mulVec.2 fun v => by simpa using s.exact.apply_apply_eq_zero v
  refine fun v => ⟨fun h => ⟨(Matrix.of L)ᵀ.map f *ᵥ v, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_sub _ f.map_sub, Matrix.sub_mulVec, Matrix.map_mul, ← Matrix.mulVec_mulVec, h]; simp
  · rintro ⟨v, rfl⟩; rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, z]; simp

theorem app_eq [Algebra C R] (c : weil K → ν → Per p R) (w) : app X c w = X.map ((algebraMap R (Per p R)).comp (algebraMap C R)) *ᵥ c w :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => Algebra.smul_def ..

theorem wtPoly_one (δ : Kˣ →ₜ* Rˣ) : wtPoly δ (Pi.single σ 1) = wt δ σ := by
  rw [wtPoly, Fintype.prod_eq_single σ fun x n => by simp [n]]; simp

theorem type_mul (ty : OfType δ m) (j) : OfType (δ * xz C j) fun x => m x + j x := fun u h => by
  rw [← xz_apply, xz_add, BlockBundleRank.mul_val, BlockBundleRank.mul_val, ty u h, ← xz_apply]

variable [HasQuad K] {t : Bool} {G : Germ K C t} (F : Frame K) (hp : p ≠ 2)
include hp

theorem pos_of_shift (h : Shift (Pi.single σ 1) η γ) (mov : σ ∉ cmType K t) (c : Cut (ofChar η) 0) (c' : Cut (ofChar γ) 0) {x}
    (m : x ∈ pos (ofChar γ) 0 t) : ∃ y ∈ pos (ofChar η) 0 t, F.shift h y = x :=
  (F.mul_bijOn (N := 1) hp (F.isPeriod h) c c' (by
    rw [Matrix.det_unique, Matrix.of_apply, ← lk, ellMonomial_single]; simp only [pow_one]
    exact Finset.dvd_prod_of_mem _ (by simpa [cmType, Bool.eq_not] using mov))).surjOn m

theorem exists_shift (mov : σ ∉ cmType K t) (fix : wt G.χ σ = 0) (k : ℕ) (ty : OfType γ m) (x : H (cst G γ * G.χ))
    (h : m σ ≤ 0 → ∀ f ∈ G.far, (spec G f γ).map x ∈ pos (ofChar (γ * pt G f)) 0 t) :
    ∃ (j δ : _) (s : Shift j δ (cst G γ * G.χ)), k ≤ j σ ∧ x ∈ LinearMap.range (F.shift s) := by
  have := char0 p C
  induction k generalizing γ m with
  | zero => exact ⟨0, cst G γ * G.χ, fun u => by simp, le_rfl, x, F.shift_self ..⟩
  | succ k ih =>
    obtain ⟨η, e, ty'⟩ : ∃ η, η = γ * emb C σ ∧ OfType η fun x => m x + (Pi.single σ 1 : _ → ℕ) x :=
      ⟨_, shift_one.1 (shift_iff.2 rfl), type_mul ty _⟩
    have s : Shift (Pi.single σ 1) (cst G η * G.χ) (cst G γ * G.χ) := by rw [shift_one, e, cst_mul, cst_emb, mul_right_comm]
    have s' (f) : Shift (Pi.single σ 1) (η * pt G f) (γ * pt G f) := by rw [shift_one, e, mul_right_comm]
    have P := fun l f (far : f ∈ G.far) => pos_of_shift F hp (s' f) mov (G.isFar f far _ _ ty').1 (G.isFar f far _ _ ty).1 (h l f far)
    have W : wt ⇑(cst G γ * G.χ) σ = algebraMap C _ (m σ) := by rw [wt_cst, fix, ty.wt_eq, add_zero]
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (F.shift s) := by
      by_cases z : m σ = 0
      · exact triv_of_points F hp s (by rw [W, z]; simp) (fun f : G.far => f.1.toRingHom) (fun r h => G.dense r fun f m => h ⟨f, m⟩) fun f =>
          ⟨_, _, spec G f γ, spec G f η, s' f, G.isLin f, ((G.isFar f f.2).avoids hp ty).1.2, ((G.isFar f f.2).avoids hp ty').1.2,
            (P z.le f f.2).imp fun _ h => h.2⟩
      · exact (F.shift_bijective hp s (by rw [wtPoly_one, W]; exact (Int.cast_ne_zero.2 z).isUnit.map _)).2 x
    obtain ⟨j, δ, u, le, z, rfl⟩ := ih ty' y fun l f far => by
      have l : m σ < 0 := by simp at l; omega
      obtain ⟨z, m, e⟩ := P l.le f far
      rwa [← F.shift_injective hp (s' f) (.of_ne_zero (by rw [wtPoly_one, (spec G f γ).wt_eq (G.isLin f), W]; simpa using l.ne))
        (e.trans (F.map_shift _ (spec G f η) (G.isLin f) s (s' f) y))]
    have v : Shift (Pi.single σ 1 + j) δ (cst G γ * G.χ) := by
      rw [shift_iff, shift_iff.1 u, shift_iff.1 s, mul_assoc _ (xz _ _), ← xz_add]; simp only [Pi.add_apply, Nat.cast_add]
    exact ⟨_, δ, v, by simp; omega, z, (F.shift_shift s u v z).symm⟩

theorem triv_of_inPos (ty : OfType γ m) (mov : σ ∉ cmType K t) (fix : wt G.χ σ = 0) {c} (h : G.InPos (ofChar γ) c) (k : ℕ) :
    Triv F γ σ k (G.ev G.centre c · ()) := by
  rw [inPos_char] at h
  obtain ⟨j, δ, s, le, r⟩ := exists_shift F hp mov fix k ty _ fun _ => h.2
  exact (triv_of_range F hp s le h.1 r).map (spec_centre G γ) (G.isLin _)

theorem exists_section (ses : IsShortExactSequence V U U' X Y) (a : IsAlg V) (a' : IsAlg U') {e c} (he : cob (twist U η⁻¹) e = app X c) (ty : OfType δ m)
    (hk : ∀ σ ∉ cmType K t, k σ = 0) (onto : G.Onto (twist U (δ * xz C (k ·))) (twist U' (δ * xz C (k ·))) Y) {s}
    (d : ∀ w, lk G.R F k ∣ dd (cst G (η * δ) * G.χ) w s) :
    ∃ b y, G.centre b ≠ 0 ∧ G.InPos (twist V δ) y ∧ ∀ w, ∃ x, y w = lk G.R F k • x - (b • s) • (up G ∘ c w) := by
  choose β d using d
  obtain ⟨ι, hι⟩ : ∃ ι, (algebraMap G.R (Per p G.R)).comp (algebraMap C G.R) = ι := ⟨_, rfl⟩
  have U₁ {α β : Type} [Fintype β] (A : Matrix α β C) (x i) : up G ((A.map (algebraMap C _) *ᵥ x) i) = (A.map ι *ᵥ (up G ∘ x)) i := by
    simp [Matrix.mulVec, dotProduct, ← hι]
  replace he (w) : cob (twist U η⁻¹) e w = X.map (algebraMap C _) *ᵥ c w := (congrFun he w).trans (app_eq ..)
  obtain ⟨e', he'⟩ : ∃ e', Y.map (algebraMap C _) *ᵥ e = e' := ⟨_, rfl⟩
  have inv (w) : cob (twist U' η⁻¹) e' w = 0 := by
    rw [← he', cob_apply, ← BlockSummands.tw_mulVec (period_const (ses.twist η⁻¹).right), ← Matrix.mulVec_sub, ← cob_apply, he]
    exact (exact_map ses _).apply_apply_eq_zero _
  have T {α : Type} [Fintype α] [DecidableEq α] (W : ContinuousWeilRep K C α) (w i j) :
      G.rep (twist W δ) w i j = (cst G (η * δ) * G.χ) (recip w) * algebraMap C G.R (twist W η⁻¹ w i j) := by
    rw [show twist W δ = twist (twist W η⁻¹) (η * δ) by rw [twist_twist, inv_mul_cancel_left]]
    generalize twist W η⁻¹ = W
    simp [Germ.rep]; ring
  obtain ⟨b, z, ne, pos, lift⟩ := onto (fun w i => up G (e' i) * β w) (Germ.inPos_polar (x := fun i => up G (e' i) * s) hp F hk (by
    rw [← cst_xz, ← cst_inv, ← rep_twist, twist_twist, mul_inv_cancel_right]
    ext w i; rw [cob_up G _ (T U'), inv, d]; simp; ring))
  choose x hx using fun w => (exact_map ses ι (z w - (b • β w) • (X.map ι *ᵥ (up G ∘ c w) + up G ∘ e))).1 (by
    have := congrFun lift w
    rw [app_eq, hι] at this
    rw [Matrix.mulVec_sub, this, Matrix.mulVec_smul, Matrix.mulVec_add, (exact_map ses ι).apply_apply_eq_zero, zero_add]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, ← U₁, he']; simp [mul_comm])
  refine ⟨b, fun w => lk G.R F k • x w - (b • s) • (up G ∘ c w), ne, ((ses.twist δ).inPos_iff hp (a.twist ty) (a'.twist ty) _).1 ?_, fun w => ⟨_, rfl⟩⟩
  rw [← twist_twist] at pos
  refine (congrArg _ ?_).mp (inPos_sub_cob (inPos_mul (period_eig (eigen_ellMonomial C F k hp) _) pos) (b • fun i => up G (e i) * s))
  ext w i
  rw [app_eq, hι, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, map_smul, Matrix.diagonal_map (map_zero _)]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, cob_up G _ (T U), he, map_add, U₁, d, Matrix.mulVec_diagonal, const_periodPower, smul_eq_mul]
  simp only [Algebra.smul_def, Function.comp_apply]; ring

variable (G) in
theorem exists_unit (hk : ∀ σ ∉ cmType K t, k σ = 0) : ∃ s, (∀ w, lk G.R F k ∣ dd G.χ w s) ∧ dn G G.centre s = 1 := by
  have cong {σ x y w} (h : F.ell G.R σ ^ k σ ∣ dd G.χ w x) (e : F.ell G.R σ ^ k σ ∣ y - x) : F.ell G.R σ ^ k σ ∣ dd G.χ w y := by
    obtain ⟨z, e⟩ := e
    rw [sub_eq_iff_eq_add.1 e, map_add, ((eig_ell G.R F σ hp).pow _).characterCoboundary_eigen_mul]; exact dvd_add (dvd_mul_right ..) h
  have (σ : Emb p K) : ∃ s, (∀ w, F.ell G.R σ ^ k σ ∣ dd G.χ w s) ∧ dn G G.centre s = 1 := by
    obtain h | h := em' (σ ∈ cmType K t)
    · exact ⟨1, by simp [hk σ h]⟩
    obtain ⟨s, d, v⟩ := exists_polar F hp (G.rigid σ h) (k σ)
    have S : Spec G.centre.toRingHom G.χ 1 := ⟨hom_dn G _, centre_χ G⟩
    have := polar_unique (δ := 1) (σ := σ) (n := k σ) (s := 1 - dn G G.centre s) F hp (wt_one σ) (fun w => by
      have := map_dvd (dn G G.centre) (d w)
      rw [map_pow, dn_ell, dn, map_aux_naturality S] at this
      rw [map_sub]; exact dvd_sub (by simp [characterCoboundary_apply]) this) (by simp [val_dn, v])
    exact ⟨s + up G (1 - dn G G.centre s), fun w => cong (d w) (by simpa using map_dvd (up G) this), by simp⟩
  choose s d v using this
  have cop : Pairwise (Function.onFun IsCoprime fun σ => F.ell G.R σ ^ k σ) := fun σ τ n => (F.isCoprime_ell hp σ n).pow
  have : Nonempty (Emb p K) := ⟨K.val⟩
  obtain ⟨e, one, de⟩ : ∃ e : Emb p K → Per p G.R, ∑ σ, e σ = 1 ∧ ∀ σ τ, σ ≠ τ → F.ell G.R σ ^ k σ ∣ e τ := by
    obtain ⟨μ, h⟩ := exists_sum_eq_one_iff_pairwise_coprime'.2 cop
    exact ⟨_, h, fun σ τ n => (Finset.dvd_prod_of_mem (fun σ => F.ell G.R σ ^ k σ) (by simpa using n)).mul_left _⟩
  refine ⟨∑ σ, e σ * s σ, fun w => Fintype.prod_dvd_of_coprime cop fun σ => cong (d σ w) ?_, by simpa [v] using congrArg (dn G G.centre) one⟩
  rw [← one_mul (s σ), ← one, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun τ _ => ?_
  obtain rfl | n := eq_or_ne σ τ
  · simp
  · rw [← mul_sub]; exact (de σ τ n).mul_right _

theorem span_exp {χ} (far : IsFar χ) (ty : OfType γ m) (h : ∀ σ ∈ cmType K t, Pos (γ * χ) σ) :
    Submodule.span C (F.exp (γ * χ) '' cmType K t) = pos (ofChar (γ * χ)) 0 t := by
  have := (rank_le hp (γ * χ)).1
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨σ, m, rfl⟩
    exact (by simpa [cmType] using m : side σ = t) ▸ F.exp_mem_pos hp (h σ m)
  rw [(far _ _ ty).2]
  obtain e | ne := (cmType K t).eq_empty_or_nonempty
  · exact (Finset.card_eq_zero.2 e).trans_le (Nat.zero_le _)
  rw [Set.image_eq_range, finrank_span_eq_card ((F.exp_independent (I := cmType K t) hp ne h).2 fun _ _ => (far.avoids hp ty).2 _)]
  simp

end ArtinAllFields.EF.LocalAtP.Kinds
