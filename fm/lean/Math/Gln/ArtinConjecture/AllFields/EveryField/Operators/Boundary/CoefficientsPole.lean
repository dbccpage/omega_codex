import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Coefficients
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch ArtinAllFields.Cx Finset
open Sh.Face (low)
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

section
variable {M N P : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] [AddCommGroup P] [Module B P] [DifferentialGrading P]

theorem htpy_tensor (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {f f' : M →ₗ[R] M} {g g' : N →ₗ[R] N} (hf : IsHom 0 f') (hg : IsHom 0 g) :
    Htpy R 0 f f' → Htpy R 0 g g' → Htpy R 0 (TensorProduct.map f g) (TensorProduct.map f' g') := by
  rintro ⟨F, a, e⟩ ⟨G, b, k⟩
  obtain ⟨s, hs⟩ := KunnethModels.exists_map hM fun n => n.negOnePow.val • f'
  refine ⟨TensorProduct.map F g + TensorProduct.map s G, fun n z m => KunnethModels.X_le hM hN 
    ((DifferentialGrading.X (n + 1)).comap (TensorProduct.map F g + TensorProduct.map s G).toAddMonoidHom) (fun i j e x mx y my => ?_) m,
    KunnethModels.ind₂ hM hN (fun i j x mx y _ => ?_) fun _ _ a b => ?_⟩
  · exact add_mem (s := DifferentialGrading.X (M := M ⊗[R] N) _) (KunnethModels.tmul_mem (a mx) (hg.deg my) (by omega))
      (KunnethModels.tmul_mem (x := s x) (i := i + 0) (hs mx ▸ zsmul_mem (hf.deg mx) _) (b my) (by omega))
  · simp [d_tmul hM hN mx, d_tmul hM hN (n := i + 1) (a mx), d_tmul hM hN (n := i) (hf.deg mx), hs mx, hs (x := d x) (hM.deg_dLin mx), hf.comm, hg.comm,
      ← TensorProduct.smul_tmul', Int.negOnePow_add, pow_succ, -zsmul_eq_mul, TensorProduct.neg_tmul]
    rw [eq_sub_of_add_eq (e x).symm, eq_sub_of_add_eq (k y).symm]
    obtain h | h := neg_one_pow_eq_or ℤ i <;> simp [Int.coe_negOnePow_natCast, h, TensorProduct.sub_tmul, TensorProduct.tmul_sub] <;> abel
  · simp only [map_add]; rw [add_sub_add_comm, a, b]; abel

theorem htpy_sum (hM : IsDifferentialGraded R M) {ι : Type} [Fintype ι] {f g : ι → M →ₗ[R] M} (r : ι → R) (h : ∀ i, Htpy R 0 (f i) (g i)) :
    Htpy R 0 ⇑(∑ i, r i • f i) ⇑(∑ i, r i • g i) := by
  choose H a e using h
  refine ⟨∑ i, r i • H i, fun n x m => ?_, fun x => by simp [← sum_sub_distrib, ← smul_sub, e, sum_add_distrib, hM.d_smul]⟩
  rw [LinearMap.sum_apply]; exact sum_mem fun i _ => hM.smul_mem _ (a i m)

theorem IsExt.good {v : M →ₛₗ[algebraMap R B] P} (e : IsExt v) (ℓ : B →ₗ[R] R) : Good (J := Empty) (.id R B) ℓ 1 0 v 0 := by
  obtain ⟨D, k⟩ : ∃ D : P →+ M, ∀ (b : B) y, D (b • v y) = ℓ b • y := e.equiv.elim fun E k =>
    ⟨(TensorProduct.lift (LinearMap.lsmul R M ∘ₗ ℓ)).toAddMonoidHom.comp E.symm.toAddMonoidHom, by simp [← k, TensorProduct.smul_tmul']⟩
  have ind {T : P → Prop} (of : ∀ (b : B) y, T (b • v y)) (add : ∀ a b, T a → T b → T (a + b)) : ∀ y, T y :=
    KunnethModels.ind e.dg' (fun _ _ m => e.ind m (fun _ _ _ => of _ _) add) add
  exact ⟨e.dg, e.dg', D, ⟨fun n y m => e.ind m (fun b y m => by rw [k, add_zero]; exact e.dg.smul_mem _ m) fun _ _ a b => by rw [map_add]; exact add_mem a b,
    ind (by simp [k, e.dg.d_smul, e.dg'.d_smul, e.hom.comm]) (by simp +contextual)⟩,
    fun r => ind (by simp [smul_smul, k, ← Algebra.smul_def]) (by simp +contextual), by simp, by simpa⟩
end

variable {p n n' N : ℕ} [Fact p.Prime] {K W V ι J : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] [Algebra ℤ_[p] B] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module B V] [Fintype ι] [Fintype J] (X : Side p K) {S S' : Set (Pl K)}

section
variable {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* Bˣ} (c : IsChar p S δ) (e : ∀ i x, δ' i x = algebraMap R B (δ i x))
include c e

theorem isChar_map : IsChar p S δ' := ⟨c.lev, by simpa using c.nil.map (algebraMap R B), fun i => by
  convert (c.smooth i).comp (Units.map (algebraMap R B).toMonoidHom) using 1; exact funext fun _ => Units.ext (e _ _)⟩

theorem algebraMap_comp_mem_flagged : ∀ f ∈ X.principalSeriesAt R S δ, (algebraMap R B).toSemilinearMap ∘ f ∈ X.principalSeriesAt B S δ' := fun f m b t k y => by
  have ep (T) (x : (Af K)ˣ) : Units.map (algebraMap R B).toMonoidHom (eps p T R x) = eps p T B x := Units.ext (map_padic c.nil _ _)
  have de (i x) : δ' i x = Units.map (algebraMap R B).toMonoidHom (δ i x) := Units.ext (e i x)
  have : X.wt S δ' t = Units.map (algebraMap R B).toMonoidHom (X.wt S δ t) := by
    simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, map_inv,
      map_mul, map_pow, ep, de]
  simp [this, m b t k y]

theorem isExt_change_low_flagged : IsExt (change (algebraMap R B).toSemilinearMap (low X S (X.principalSeriesAt R S δ)) (low X S (X.principalSeriesAt B S δ'))) := by
  have k := isChange_sys X S (algebraMap_comp_mem_flagged X c e) ∅
  obtain ⟨F, e⟩ := X.exists_baseChange (A := ∅) c (fun _ h => h.elim) fun i _ => e i _
  refine ⟨X.valid_sys.isDifferentialGraded₂, X.valid_sys.isDifferentialGraded₂, k.isHom X.valid_sys X.valid_sys, F, fun y => ?_⟩
  exact Sys.Ch.ind (fun s f m => (e s f m).trans (k.of m).symm) (fun _ _ a b => by rw [TensorProduct.tmul_add, map_add, map_add, a, b]) y
end

variable {X} [NeZero n] [NeZero n'] [NeZero N] {χ χ₁ χ₂ : Kˣ →* B} {c : Ker N N K B} {c₁ : Ker n n K B} {c₂ : Ker n' n' K B} {la : (Af K)ˣ → B}
  {la₁ la₂ : ι → (Af K)ˣ → B} {w : W →ₛₗ[algebraMap R B] V}

variable (X S' w) in
structure IsUp (Ψ : OrdinaryCoefficientSystem N K R W) (Θ : OrdinaryCoefficientSystem N K B V) : Prop where
  ord : X.IsOrd S' Ψ
  ord' : X.IsOrd S' Θ
  ch : IsChange w Ψ Θ

theorem htpy_of_pole {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ₁ : OrdinaryCoefficientSystem n K R W} {Ψ₂ : OrdinaryCoefficientSystem n' K R W} {Θ Θ₁ Θ₂} (u : IsUp X S' w Ψ Θ) (u₁ : IsUp X S' w Ψ₁ Θ₁) (u₂ : IsUp X S' w Ψ₂ Θ₂)
    (hu : IsHom 0 (change w Ψ Θ)) (e₁ : IsExt (change w Ψ₁ Θ₁)) (e₂ : IsExt (change w Ψ₂ Θ₂)) {f : Ψ.Ch →ₗ[R] Ψ₁.Ch ⊗[R] Ψ₂.Ch} {f' : Θ.Ch →ₗ[B] Θ₁.Ch ⊗[B] Θ₂.Ch} {e}
    (hf : IsHom e f') (comm : ∀ x, f' (change w Ψ Θ x) = TensorProduct.map (change w Ψ₁ Θ₁) (change w Ψ₂ Θ₂) (f x))
    (z : IsZeta X S' χ c la) (z₁ : ∀ i, IsZeta X S' χ₁ c₁ (la₁ i)) (z₂ : ∀ i, IsZeta X S' χ₂ c₂ (la₂ i)) {r : ι → B}
    (H : Htpy B e (f' ∘ₗ X.zeta S' c la Θ) ((∑ i, r i • TensorProduct.map (X.zeta S' c₁ (la₁ i) Θ₁) (X.zeta S' c₂ (la₂ i) Θ₂)) ∘ₗ f')) {t : B →+ B}
    (p₁ : ∀ i, Htpy B 0 (coeff X S' c₁ (la₁ i) t Θ₁) 0) (p₂ : ∀ i, Htpy B 0 (coeff X S' c₂ (la₂ i) t Θ₂) 0) {ℓ : B →ₗ[R] R} {ℓ₁ ℓ₂ : ι → J → B →ₗ[R] R}
    (eq : ∀ i a b, ℓ (r i * ((a - t a) * (b - t b))) = ∑ j, ℓ₁ i j a * ℓ₂ i j b) : Htpy R e (f ∘ₗ coeffs X S' c la Ψ ℓ)
      ((∑ i, ∑ j, TensorProduct.map (coeffs X S' c₁ (la₁ i) Ψ₁ (ℓ₁ i j)) (coeffs X S' c₂ (la₂ i) Ψ₂ (ℓ₂ i j))) ∘ₗ f) := by
  have cut {N} [NeZero N] {χ} {c : Ker N N K B} {la} {Θ : OrdinaryCoefficientSystem N K B V} (z : IsZeta X S' χ c la) (k : X.IsOrd S' Θ) (h : Htpy B 0 (coeff X S' c la t Θ) 0) :
      Htpy B 0 (X.zeta S' c la Θ) (coeff X S' c la (.id B - t) Θ) := h.imp fun _ => .imp_right fun e x => by
    obtain ⟨_, _, _, s⟩ := z.finite k x
    rw [← e, ← show _ = X.zeta S' c la Θ from z.coeff_ringHom k (.id B)]
    simp [s, sub_smul]
  obtain ⟨G, dG, eG⟩ := htpy_sum (e₁.dg'.tensor e₂.dg') r fun i => htpy_tensor e₁.dg' e₂.dg' ((z₁ i).isHom _ u₁.ord')
    (g := X.zeta S' c₂ (la₂ i) Θ₂) ((z₂ i).toZ'.isHom u₂.ord'.toPair') (cut (z₁ i) u₁.ord' (p₁ i)) (cut (z₂ i) u₂.ord' (p₂ i))
  obtain ⟨H, dH, eH⟩ := H
  obtain ⟨D, hD, lin, -, ret⟩ := ((e₁.good ℓ).left e₂).down
  simp only [one_smul, AlgHom.id_apply] at ret
  have key (i y) : D (r i • TensorProduct.map (coeff X S' c₁ (la₁ i) (.id B - t) Θ₁) (coeff X S' c₂ (la₂ i) (.id B - t) Θ₂)
      (TensorProduct.map (change w Ψ₁ Θ₁) (change w Ψ₂ Θ₂) y)) =
      ∑ j, TensorProduct.map (coeffs X S' c₁ (la₁ i) Ψ₁ (ℓ₁ i j)) (coeffs X S' c₂ (la₂ i) Ψ₂ (ℓ₂ i j)) y := by
    induction y with
    | zero => simp
    | add _ _ a b => simp only [map_add, smul_add, a, b, sum_add_distrib]
    | tmul x y =>
      obtain ⟨⟨_, _, _, _, a, b⟩, _, _, _, _, a', b'⟩ := expand (z₁ i) u₁.ord u₁.ord' u₁.ch x, expand (z₂ i) u₂.ord u₂.ord' u₂.ch y
      have ret (b : B) (x y) : D (b • change w Ψ₁ Θ₁ x ⊗ₜ change w Ψ₂ Θ₂ y) = _ := ret b (x ⊗ₜ y)
      simp only [TensorProduct.map_tmul, a _, a' _, b, b', TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, smul_sum, smul_smul, map_sum, ret, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, eq, sum_smul]
      exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  refine ⟨⟨⟨fun x => D ((H + G ∘ₗ f') (change w Ψ Θ x)), fun _ _ => by simp only [map_add]⟩, fun _ _ => by simp only [LinearMap.map_smulₛₗ, RingHom.id_apply, lin]⟩,
    fun n x m => ?_, fun x => ?_⟩
  · have := hD.deg (add_mem (dH (hu.deg m)) (by simpa [add_assoc] using dG (hf.deg (hu.deg m)) : G (f' (change w Ψ Θ x)) ∈ _))
    rwa [add_zero, add_zero] at this
  have := congr(D ($(eH (change w Ψ Θ x)) + $(eG (f' (change w Ψ Θ x)))))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sub_add_sub_cancel] at this
  refine .trans ?_ (this.trans (by simp [hD.comm, hf.comm, hu.comm]; abel))
  obtain ⟨_, _, _, _, a, b : X.zeta S' c la Θ _ = _⟩ := lifts_zeta z u.ord u.ord' (.id R B) u.ch x
  simp only [LinearMap.comp_apply, a ℓ, b, map_sub, map_sum, map_smul, comm, ret, LinearMap.sum_apply, LinearMap.smul_apply, key, AlgHom.id_apply]

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
