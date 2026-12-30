import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.Jets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.QuadraticLattices
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]} {f f' : ℂ → ℂ → ℂ} {g g' : ℂ_[p]⟦X⟧}

theorem ι_emb (Q : Quad p k 𝔈) (s : Bool) (x : k) : Q.ι (Q.emb s x) = e2 s (Q.e x) := Kron.ι_eq Q s x

theorem norm_e_le_iff (Q : Quad p k 𝔈) (x : k) : ‖Q.e x‖ ≤ 1 ↔ ∃ n : ℕ, ¬ p ∣ n ∧ IsIntegral ℤ (n * x) := Kron.norm_le_iff Q x

theorem dense_away (Q : Quad p k 𝔈) {L : AddSubgroup k} (h : IsLattice L) : Dense (Q.e '' away p L) := Kron.dense Q h

theorem psi_e (Q : Quad p k 𝔈) (s : Bool) {x : k} (h : ∃ n : ℕ, IsIntegral ℤ ((p : k) ^ n * x)) :
    psi 𝔈.toRoots (Q.e x) = Q.ι (Complex.exp (2 * π * Complex.I * (Q.emb s x + conj (Q.emb s x)))) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, e⟩ : ∃ m : ℤ, Algebra.trace ℚ k x = m / p ^ n := ⟨Algebra.trace ℤ (𝓞 k) ⟨_, h⟩, eq_div_of_mul_eq (NeZero.ne _) (by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, map_pow, map_natCast]; exact (Algebra.coe_trace_int ⟨_, h⟩).symm)⟩
  have t : Algebra.trace ℚ_[p] _ (Q.e x) = m • (1 / (p : ℚ_[p]) ^ n) := (algebraMap ℚ_[p] ℂ_[p]).injective (by
    rw [trace_eq_sum_embeddings, ← (e2_bijective (p := p)).sum_comp, Fintype.sum_bool, ← ι_emb, ← ι_emb, ← map_add, ← Kron.trace_eq, e]
    simp [div_eq_mul_inv])
  rw [show Q.emb s x + conj (Q.emb s x) = Q.emb true x + Q.emb false x by cases s <;> simp [Quad.emb, add_comm], ← Kron.trace_eq, e,
    psi, t, ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val, ← P.Roots.ζ, Q.ζ_eq, ← map_zpow₀, ← Complex.exp_int_mul]
  exact congrArg (fun z => Q.ι (Complex.exp z)) (by push_cast; ring)

theorem Rep.const (c : ℂ) : Rep Q s Ω (fun _ _ => c) (Q.ι c • 1) :=
  ⟨(SeriesBoundedBy.conv (g := 1) (C := 1) fun n => by rw [coeff_one]; split_ifs <;> simp).smul _, _, Kron.isLattice_OK, fun _ _ => Kron.Jet.const c⟩

theorem Rep.add (h : Rep Q s Ω f g) (h' : Rep Q s Ω f' g') : Rep Q s Ω (f + f') (g + g') :=
  let ⟨v, _, l, e⟩ := h; let ⟨v', _, l', e'⟩ := h'
  ⟨v.add v', _, Kron.lat_inf l l', fun a m => Kron.Jet.add v v' (e a (Kron.away_inf m).1) (e' a (Kron.away_inf m).2)⟩

theorem Rep.mul (h : Rep Q s Ω f g) (h' : Rep Q s Ω f' g') : Rep Q s Ω (f * f') (g * g') :=
  let ⟨v, _, l, e⟩ := h; let ⟨v', _, l', e'⟩ := h'
  ⟨v.mul v', _, Kron.lat_inf l l', fun a m => Kron.Jet.mul v v' (e a (Kron.away_inf m).1) (e' a (Kron.away_inf m).2)⟩

theorem Rep.deriv (h : Rep Q s Ω f g) : Rep Q s Ω (fun w => deriv (f w)) (-Ω • der 𝔈 s g) :=
  let ⟨v, _, l, e⟩ := h; ⟨(v.der 𝔈 s).smul _, _, l, fun a m => Kron.Jet.diff (e a m)⟩

theorem Rep.at_origin (h : Rep Q s Ω f g) : Kron.Jet 𝔈 s Q.ι (-Ω) 0 0 (f 0) g := by
  simpa only [map_zero, Kron.Jet] using h.jets.choose_spec.2 0 (zero_mem _)

theorem Rep.unique (h : Rep Q s Ω f g) (h' : Rep Q s Ω f' g') (hΩ : Ω ≠ 0) (e : f 0 =ᶠ[𝓝 0] f' 0) : g = g' :=
  Kron.eq_of_jets (𝔈 := 𝔈) (s := s) fun r => mul_left_cancel₀ (pow_ne_zero r (neg_ne_zero.2 hΩ)) (by
    rw [← h.at_origin.2, ← h'.at_origin.2, e.iteratedDeriv_eq])

theorem IsParam.exists_unit (h : IsParam Q s Ω) {m : ℕ} {F : ℂ → ℂ} (hF : IsQuasi Q s m 0 F) (hF' : IsQuasi Q s m 0 F⁻¹) (h0 : F 0 = 1) :
    ∃ U, IsDefinedOverWitt U ∧ SeriesBoundedBy U 1 ∧ constantCoeff U = 1 ∧ Rep Q s Ω (fun _ => F) U := by
  obtain ⟨U, w, r⟩ := h.rep m _ hF
  obtain ⟨V, -, r'⟩ := h.rep m _ hF'
  have c : constantCoeff U = 1 := by simpa [Kron.j_zero, h0] using (r.at_origin.2 0).symm
  have := (r.mul r').unique (.const 1) h.ne ((r.at_origin.1.continuousAt.eventually_ne (h0.trans_ne one_ne_zero)).mono fun _ => mul_inv_cancel₀)
  exact ⟨U, w, by simpa [c] using le_of_mul_eq_one r.conv r'.conv (by simpa using this), c, r⟩

end ArtinSoluble.L.Op.EllipticFunctions
