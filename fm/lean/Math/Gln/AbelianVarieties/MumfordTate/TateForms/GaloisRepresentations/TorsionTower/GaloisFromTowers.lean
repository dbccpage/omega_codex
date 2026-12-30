import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem zmod_lim [Fact l.Prime] (a : ∀ ν, ZMod (l ^ ν))
    (h : ∀ ν, ZMod.castHom (pow_dvd_pow l ν.le_succ) (ZMod (l ^ ν)) (a (ν + 1)) = a ν) :
    ∃ γ : ℤ_[l], ∀ ν, PadicInt.toZModPow ν γ = a ν := by
  have hl : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hd : ∀ i, (l : ℤ) ^ i ∣ ((a (i + 1)).val : ℤ) - ((a i).val : ℤ) := by
    intro i
    have e : (((a i).val : ℤ) : ZMod (l ^ i)) = (((a (i + 1)).val : ℤ) : ZMod (l ^ i)) := by
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_val]
      exact (h i).symm
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    exact_mod_cast this
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun ν => ((a ν).val : ℤ)) l hd), fun ν => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hd]
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem exp_one_div_pow_eq_one {N : ℕ} (hN : N ≠ 0) : ee (1 / (N : ℝ)) ^ N = 1 := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : (N : ℂ) * (2 * Real.pi * I * ((1 / (N : ℝ) : ℝ) : ℂ)) = 2 * Real.pi * I := by
    push_cast
    field_simp
  rw [e, Complex.exp_two_pi_mul_I]

theorem torsionThetaValue_pow_succ_mul (hl : l ≠ 0) (ν : ℕ) (m : Fin (g + g) → ℤ) :
    Φ.Y (l ^ (ν + 1)) (fun k => (l : ℤ) * m k) = Φ.Y (l ^ ν) m := by
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have e : rq (l ^ (ν + 1)) (8 • fun k => (l : ℤ) * m k) = rq (l ^ ν) (8 • m) := by
    funext k
    simp only [rq, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    field_simp
  funext i y
  unfold Raw.Y
  rw [e]

theorem zmod_matrix_eq_of_mulVec_imp {N : ℕ} [NeZero N] (A B : Mx g (ZMod N))
    (h : ∀ m m' : Fin (g + g) → ℤ, (fun i => (m' i : ZMod N)) = A *ᵥ (fun i => (m i : ZMod N)) →
      (fun i => (m' i : ZMod N)) = B *ᵥ (fun i => (m i : ZMod N))) : A = B := by
  have hv : ∀ m : Fin (g + g) → ℤ, A *ᵥ (fun i => (m i : ZMod N)) = B *ᵥ (fun i => (m i : ZMod N)) := by
    intro m
    have e : (fun i => ((((A *ᵥ (fun i => (m i : ZMod N))) i).val : ℤ) : ZMod N)) = A *ᵥ (fun i => (m i : ZMod N)) := by
      funext i
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have := h m _ e
    rw [e] at this
    exact this
  ext i j
  have := congr_fun (hv fun k => if k = j then 1 else 0) i
  simpa [Matrix.mulVec, dotProduct, Int.cast_ite] using this

theorem exists_tower_aut_eq_galois_action_on_values (h : Std Φ K l) {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {z x} (hz : z ∈ Φ.T)
    (hg : Φ.Good io z) (hx : Φ.Near io z x) {N : ℕ} (X : Tow Φ K N) (σ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p]) :
    ∃ ψ : X.S →+* ℂ_[p], (∀ f, ψ f = Φ.val io z x (ext Φ f)) ∧
      ∃ s : X.G, ∀ f : X.S, σ (Φ.val io z x (ext Φ f)) = Φ.val io z x (ext Φ (s.1 f)) := by
  obtain ⟨ψ, hψ⟩ := val_hom h X io hz hg hx
  obtain ⟨ψr, hψr⟩ := val_reg h io hz hg hx
  have key := (X.sep ℂ_[p] ψ).2.1 ((σ : ℂ_[p] →+* ℂ_[p]).comp ψ) (by
    intro f hf
    have hm := (hψr ⟨f.1, hf⟩).2.2
    rw [(hψr ⟨f.1, hf⟩).1] at hm
    rw [RingHom.comp_apply, (hψ f).1]
    exact σ.commutes ⟨_, hm⟩)
  obtain ⟨s, hs, hsf⟩ := key
  refine ⟨ψ, fun f => (hψ f).1, ⟨s, hs⟩, fun f => ?_⟩
  have := hsf f
  rw [RingHom.comp_apply, (hψ f).1, (hψ _).1] at this
  exact this

theorem galois_proportional_iff_towerRep_mulVec (h : Φ.Fam l) {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {z x} (hz : z ∈ Φ.T) {N : ℕ} [NeZero N]
    (X : Tow Φ K N) (σ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p]) (ψ : X.S →+* ℂ_[p])
    (hψ : ∀ f, ψ f = Φ.val io z x (ext Φ f)) (s : X.G)
    (hs : ∀ f : X.S, σ (Φ.val io z x (ext Φ f)) = Φ.val io z x (ext Φ (s.1 f))) (m m' : Fin (g + g) → ℤ) :
    (∃ c, ∀ i, σ (Φ.val io z x (Φ.Y N m i)) = c * Φ.val io z x (Φ.Y N m' i)) ↔
      (fun i => (m' i : ZMod N)) = X.r s *ᵥ (fun i => (m i : ZMod N)) := by
  have hY : ∀ m i, Φ.val io z x (Φ.Y N m i) = ψ ⟨_, X.fibreDerivative_mem m i 0⟩ := fun m i => by
    rw [hψ, val_Y h io hz]
  have hσ : ∀ m i, σ (Φ.val io z x (Φ.Y N m i)) = ψ (s.1 ⟨_, X.fibreDerivative_mem m i 0⟩) := fun m i => by
    rw [hψ, ← hs ⟨_, X.fibreDerivative_mem m i 0⟩, val_Y h io hz]
  have hze : ψ ⟨_, X.rootOfUnity_mem₃⟩ ≠ 0 := by
    intro h0
    have h1 : (⟨_, X.rootOfUnity_mem₃⟩ : X.S) ^ N = 1 :=
      Subtype.ext (funext fun τ => by
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, Pi.pow_apply, Pi.one_apply]
        exact exp_one_div_pow_eq_one (NeZero.ne N))
    have := congrArg ψ h1
    rw [map_pow, map_one, h0, zero_pow (NeZero.ne N)] at this
    exact zero_ne_one this
  constructor
  · rintro ⟨c, hc⟩
    let w := X.r s *ᵥ (fun i => (m i : ZMod N))
    let m'' : Fin (g + g) → ℤ := fun i => ((w i).val : ℤ)
    have hm'' : (fun i => (m'' i : ZMod N)) = w := by
      funext i
      simp only [m'', Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨e, he⟩ := X.law s m m'' hm''
    have key : ∀ i, ψ ⟨_, X.fibreDerivative_mem m'' i 0⟩ = (c / ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e) * ψ ⟨_, X.fibreDerivative_mem m' i 0⟩ := by
      intro i
      have h1 := hc i
      rw [hσ, hY, he i 0, map_mul, map_pow] at h1
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hze), ← h1]
      ring
    have := ((X.sep ℂ_[p] ψ).2.2 m'').2 m' _ key
    funext i
    rw [← this i]
    exact congr_fun hm'' i
  · intro hm
    obtain ⟨e, he⟩ := X.law s m m' hm
    refine ⟨ψ ⟨_, X.rootOfUnity_mem₃⟩ ^ e, fun i => ?_⟩
    rw [hσ, hY, he i 0, map_mul, map_pow]

theorem galois_of_nonempty_towers (hT : AllF fun {_ _ _} Φ K l _ => ∀ ν, Nonempty (Tow Φ K (l ^ ν))) : GalStmt := by
  intro K₀ n g l hlp Φ K hF hK hfin hee p hpp io z x hz hfld hg hx σ
  have h : Std Φ K l := ⟨hF, hK, hfin⟩
  have hl0 : l ≠ 0 := hlp.out.ne_zero
  haveI hN : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ hl0⟩
  have hA : ∀ ν, ∃ A : Mx g (ZMod (l ^ ν)), ∀ m m' : Fin (g + g) → ℤ,
      (∃ c, ∀ i, σ (Φ.val io z x (Φ.Y (l ^ ν) m i)) = c * Φ.val io z x (Φ.Y (l ^ ν) m' i)) ↔
        (fun i => (m' i : ZMod (l ^ ν))) = A *ᵥ (fun i => (m i : ZMod (l ^ ν))) := by
    intro ν
    obtain ⟨X⟩ := hT K₀ n g l Φ K hF hK hfin hee ν
    obtain ⟨ψ, hψ, s, hs⟩ := exists_tower_aut_eq_galois_action_on_values h hz hg hx X σ
    exact ⟨X.r s, galois_proportional_iff_towerRep_mulVec hF hz X σ ψ hψ s hs⟩
  choose A hA using hA
  have hc : ∀ i j ν, ZMod.castHom (pow_dvd_pow l ν.le_succ) (ZMod (l ^ ν)) (A (ν + 1) i j) = A ν i j := by
    intro i j ν
    let e : Fin (g + g) → ℤ := fun k => if k = j then 1 else 0
    let w : Fin (g + g) → ZMod (l ^ (ν + 1)) := A (ν + 1) *ᵥ (fun k => (e k : ZMod (l ^ (ν + 1))))
    let m' : Fin (g + g) → ℤ := fun k => ((w k).val : ℤ)
    have h1 : (fun k => (((l : ℤ) * m' k : ℤ) : ZMod (l ^ (ν + 1)))) =
        A (ν + 1) *ᵥ (fun k => (((l : ℤ) * e k : ℤ) : ZMod (l ^ (ν + 1)))) := by
      have e1 : (fun k => (((l : ℤ) * e k : ℤ) : ZMod (l ^ (ν + 1)))) =
          (l : ZMod (l ^ (ν + 1))) • (fun k => (e k : ZMod (l ^ (ν + 1)))) := by
        funext k
        simp
      rw [e1, Matrix.mulVec_smul]
      funext k
      simp [m', w]
    have h2 := (hA (ν + 1) (fun k => (l : ℤ) * e k) (fun k => (l : ℤ) * m' k)).2 h1
    simp only [torsionThetaValue_pow_succ_mul hl0] at h2
    have h3 := congr_fun ((hA ν e m').1 h2) i
    simp only [m', w, e, Int.cast_natCast] at h3
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    simpa [Matrix.mulVec, dotProduct, Int.cast_ite] using h3
  choose γ hγ using fun i j => zmod_lim (fun ν => A ν i j) (hc i j)
  have hγA : ∀ ν, (Matrix.of γ).map (PadicInt.toZModPow ν) = A ν := fun ν => by
    ext i j
    simp [hγ]
  refine ⟨Matrix.of γ, fun γ' => ⟨fun hS => ?_, fun hS => ?_⟩, fun ν X => ?_⟩
  · ext i j
    rw [← PadicInt.ext_of_toZModPow]
    intro a
    have := congr_fun₂ (zmod_matrix_eq_of_mulVec_imp _ _ fun m m' hm => (hA a m m').1 (hS a m m' hm)) i j
    simp only [Matrix.map_apply] at this
    rw [this, Matrix.of_apply, hγ]
  · subst hS
    intro a m m' hm
    exact (hA a m m').2 (by rw [← hγA]; exact hm)
  · obtain ⟨ψ, hψ, s, hs⟩ := exists_tower_aut_eq_galois_action_on_values h hz hg hx X σ
    refine ⟨s, ?_, hs⟩
    rw [hγA]
    exact zmod_matrix_eq_of_mulVec_imp _ _ fun m m' hm => (hA ν m m').1 ((galois_proportional_iff_towerRep_mulVec hF hz X σ ψ hψ s hs m m').2 hm)

end MumfordTateTateForms.LG
