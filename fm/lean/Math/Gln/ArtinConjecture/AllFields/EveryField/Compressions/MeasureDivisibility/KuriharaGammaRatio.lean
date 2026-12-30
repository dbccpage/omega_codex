import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
namespace ArtinAllFields.EF.Rat.Mn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function LocalAtP
open scoped TensorProduct
variable {p n : ℕ} [Fact p.Prime] {O B B' : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing B] [Algebra O B] [CommRing B'] [Algebra O B']
  {k : Kind O D} {τ : Line k S} {χ : τ.T.LevelClassGroup →* Oˣ} {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ} {α : E.Λ}

variable (k) in
def RepAt (z : PlainUniversalRingEmpty O D n →ₐ[O] B) (ρ : MatRep D.K.G (Fin (n + 1)) B) : Prop := ∀ g, ρ g = k.rep ((uP O D Empty n).map z).mat g

theorem RepAt.map {z : PlainUniversalRingEmpty O D n →ₐ[O] B} {ρ} (h : RepAt k z ρ) (f : B →ₐ[O] B') : RepAt k (f.comp z) (ρ.map f.toRingHom) := fun g => by
  have e (g) : (((uP O D Empty n).map z).mat g).map f.toRingHom = ((uP O D Empty n).map (f.comp z)).mat g := by
    generalize uP O D Empty n = P; exact map_toMat ..
  rw [MatRep.map_apply, h, Kind.rep, Kind.rep, ← e, ← e]; split <;> rfl

theorem leibniz {ι : Type} (φ : B →+* B') (d : ι → B → B') (mul : ∀ i a b, d i (a * b) = d i a * φ b + φ a * d i b) {θ Ξ c c' : B} (z : φ Ξ = 0)
    (u : IsUnit (φ c)) (u' : IsUnit (φ c')) (h : Ξ ∣ c * θ) (h' : θ ∣ c' * Ξ) {v a : B'} (ha : IsUnit a) : ∃ w, ∀ i, v * d i Ξ = a * d i θ * w := by
  have z' : φ θ = 0 := by simpa [z, u.mul_right_eq_zero] using map_dvd φ h
  obtain ⟨w, e⟩ := h'
  obtain ⟨t, ht⟩ := (u'.mul ha).exists_right_inv
  refine ⟨φ w * t * v, fun i => ?_⟩
  have := congrArg (d i) e
  rw [mul, mul, z, z'] at this
  linear_combination a * t * v * this - v * d i Ξ * ht

theorem ratio_eq [IsCNL B] [PComplete p B] (sm : Line.IsSmall χ) (y : Tay E B R) (_ : IsLocalHom y.pt) {ρ : MatRep D.K.G (Fin (n + 1)) B} (h : MC.Small τ.T ρ)
    {x : D.K.G → Mat n R} (e : ∀ g, (ρ g).map y.f = k.rep x g) (s : Simple (x (frob τ.q.1) - 1).charpoly α)
    (un : IsUnit (τ.der χ (k.KuriharaMeasure τ.T' x) (x (frob τ.q.1) - 1).charpoly α τ.lam)) {θ c c'} (u : IsUnit (y.f c)) (u' : IsUnit (y.f c'))
    (d : MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T' ∣ algebraMap B _ c * θ) (d' : θ ∣ algebraMap B _ c' * MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')
    {a : R} (ha : IsUnit a) {v} (hv : ∀ i, v i = y.f (meas θ i) * a) :
    IsUnit (τ.der χ v (x (frob τ.q.1) - 1).charpoly α τ.lam) ∧ τ.ratio χ v (x (frob τ.q.1) - 1).charpoly α = τ.Γ χ x α := by
  obtain ⟨z, t, -, ht⟩ := τ.der_Xi sm y h e s
  rw [Line.Γ]
  generalize (x (frob τ.q.1) - 1).charpoly = Q at *
  have ct := ((τ.twist_eq_iff sm s _).1 rfl).1
  obtain ⟨φ, ev, alg, -, der⟩ := y.exists_ev (p := p) ct
  have up {a : R} (h : IsUnit a) := h.map (algebraMap R (R ⊗[E.κ] E.W))
  obtain ⟨w, H⟩ := leibniz φ (fun (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) θ => τ.der χ (y.f ∘ meas θ) Q α ξ) (fun ξ => (der ξ).1) ((ev _).symm.trans z)
    (alg c ▸ up u) (alg c' ▸ up u') d d' (v := t) (up ha)
  have key (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : τ.der χ (k.KuriharaMeasure τ.T' x) Q α ξ = τ.der χ v Q α ξ * w := by
    have m := y.isMeas θ
    have := m.add_integ m (F := fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g) (by
      exact (IsCont.padic (PComplete.mem_maximalIdeal p E.Λ) ((algebraMap O E.Λ).comp (padicIntHom p O)) (continuous_toAdd.comp ξ.continuous)).smul ct) (a - 1)
    rw [show (a - 1) • y.f ∘ meas θ + y.f ∘ meas θ = v from funext fun i => by simp [hv]; ring, sub_smul, one_smul, sub_add_cancel, Algebra.smul_def] at this
    exact (ht ξ).trans ((H ξ).trans (congrArg (· * w) this.symm))
  rw [key, IsUnit.mul_iff] at un
  exact ⟨un.1, (NearRatio.cancel (key _) (key _) un.2).symm⟩

open NearRatio in
theorem thin_of_fits {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (f : τ.Fits χ z α) : NearRatio.Thin (xQ τ.q z) α := by
  have k (M : Mat n E.pt) (s : M.charpoly.Separable) : (M - 1).charpoly.Separable := by
    rw [← map_one (Matrix.scalar _), Matrix.charpoly_sub_scalar]
    simpa [Polynomial.Separable, Polynomial.derivative_comp] using IsCoprime.map s (Polynomial.compRingHom (.X + 1))
  have : ((xQ τ.q z).map (algebraMap _ E.pt)).Separable := by
    rw [map_tQ_eq τ.q (f' := ((Algebra.algHom O E.Λ E.pt).comp z).comp (plainDataHom O D n)) _ fun _ => rfl, ← xQ, xQ_eq_map_dat_Q, Summands₂.Q_dat]
    exact k _ f.out.1
  intro r d
  refine this.eval₂_derivative_ne_zero (.id _) (x := algebraMap _ E.pt (α - 1)) ?_ ?_
  · exact r.map
  · rw [Polynomial.derivative_map]; exact Polynomial.IsRoot.map d

theorem simple_of_fits {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (loc : IsLocalHom z) (fit : τ.Fits χ z α) {x : Tay E _ R} (hx : x.pt = z.comp (toK O D Empty n)) :
    Simple (x.sol.mat (frob τ.q.1) - 1).charpoly α := by
  have r : (NearRatio.xQ τ.q z).IsRoot (α - 1) := fit.root
  have t := And.intro r (thin_of_fits fit)
  rw [← NearRatio.xQ_comp_toK, ← hx] at t
  rw [← Summands₂.Q_dat, ← NearRatio.xQ_eq_map_dat_Q]
  exact NearRatio.simple x (g := plainDataHom O D n) (NearRatio.small_root τ.q (NearRatio.loc_comp loc (plainDataHom O D n)) r) t.1 t.2

theorem mat_toK (z : PlainUniversalRingEmpty O D n →ₐ[O] B) : ((uP O D Empty n).map (z.comp (toK O D Empty n))).mat = ((uP O D Empty n).map z).mat := by
  rw [NearRatio.map_comp_toK]; generalize uP O D Empty n = P; rfl

theorem jet_pt (x : Tay E B E.pt) {z : B' →ₐ[O] E.Λ} {g} (h : x.pt = z.comp g) : x = ((NearRatio.cst (.id O E.Λ)).comp z).comp g :=
  Tay.ext (DFunLike.ext _ _ fun a => (x.res a).trans (by rw [h]; rfl)) h

open scoped NearRatio in
theorem has_of_dvd (sm : Line.IsSmall χ) {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (loc : IsLocalHom z) (fit : τ.Fits χ z α) {ρ} (h : MC.Small τ.T ρ) (e : RepAt k z ρ) {θ}
    (d : ∃ c ≠ 0, MC.Xi D.B k.t ((algebraMap O _).comp k.j) ρ τ.T' ∣ algebraMap E.Λ _ c * θ)
    (d' : ∃ c ≠ 0, θ ∣ algebraMap E.Λ _ c * MC.Xi D.B k.t ((algebraMap O _).comp k.j) ρ τ.T') {x : Tay E _ E.pt} (hx : x.pt = z.comp (toK O D Empty n))
    {a} (ha : x.pt a ≠ 0) {v : _ → PlainUniversalRingEmpty O D n} (hv : ∀ i, x.pt (v i) = meas θ i) : τ.Has χ x α (fun i => x.f (v i) * Ring.inverse (x.f a)) (τ.Γ χ x.sol.mat α) := by
  obtain ⟨c, ne, d⟩ := d
  obtain ⟨c', ne', d'⟩ := d'
  have un {U : Type} [CommRing U] [Algebra O U] (y : Tay E U E.pt) {c} (h : y.pt c ≠ 0) : IsUnit (y.f c) := Lat.unit_iff_r.2 (by rw [y.res]; simpa using h)
  let y := NearRatio.cst (AlgHom.id O E.Λ)
  have m : x.sol.mat = ((uP O D Empty n).map (y.f.comp z)).mat := by rw [jet_pt x hx, Tay.sol, Tay.comp_f, Tay.comp_f, mat_toK]
  have s := simple_of_fits loc fit hx
  rw [Line.Has, Summands₂.Q_dat]
  exact ratio_eq sm y ⟨fun _ => id⟩ h (by rw [m]; exact e.map y.f) s (by rw [m]; exact fit.out.2) (un y ne) (un y ne') d d' (un x ha).ringInverse
    fun i => congrArg (· * _) ((x.res _).trans (congrArg _ (hv i)))

end ArtinAllFields.EF.Rat.Mn
