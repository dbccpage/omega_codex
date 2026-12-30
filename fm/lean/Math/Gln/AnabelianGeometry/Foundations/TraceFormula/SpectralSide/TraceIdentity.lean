import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TwistVanishing
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem pb_one_self (N : B.HDiv ka K) : IsPullbackDivisor (one ka K) N N := fun x V h => by
  have : V = x := Subtype.ext h
  rw [this]

theorem weightData_level_eq_zero_iff {D : WeightData ka K Om k} (hD : D.IsValidWeightData) (x : P ka K) : D.N x = 0 ↔ x ∉ D.T :=
  ⟨fun h hx => by have := (hD.2.2.2.2 x hx).1.1; omega, hD.2.2.2.1 x⟩

theorem ev_natCast_eq_pow_mul_powerSum (sq : Om) (A : Sat ka K Om) (V : P ka K) (j : ℕ) : ev k sq A (V, (j : ℤ)) = sq ^ ((k - 1) * V.deg * j) * psm (A V) j := by
  simp [ev, psm]

theorem sum_trace_eq_cuspFormSpan_trace (hIR : IR) (hSC : MapsToCuspFormsBothSides) (hS0 : S0) {gen K0 om} {ψ : AddChar ka Om} (hF : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {D : WeightData ka K Om (k + 1)} (hK : ∀ z ∈ D.T, K0 z = 0) (hD : D.IsValidWeightData) {m v ω} (hty : TyS om ψ pi m D v ω) (X : Ce ka K) (hX : X.IsValidConstantExtension) {N'} (hN : IsPullbackDivisor X D.N N')
    {r l Φ} (hl : IsLegListOffPlaces X D r l) (hΦ : IsShiftedBaseKernel X D r Φ) :
    IsEllipticSupported X (kr l Φ) ∧ ∑ d ∈ Finset.range D.b, Tr X N' d (kr l Φ) = trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' (kr l Φ)) := by
  have := hF.2.2.1
  refine ⟨(hIR ka K Om gen K0 om ψ k hF pi D.T hpi hK X m D r l Φ hX hD rfl hl hΦ (Or.inr ⟨v, ω, hty⟩)).2, ?_⟩
  have h := (hS0 ka K X Om (k + 1) hX (by omega) hF.2.2.2.1 D N' hD hN Unit (fun _ => 1) r (fun _ => l) Φ (fun _ => hl) hΦ).2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at h
  exact (h fun φ hφ => hSC ka K Om gen K0 om ψ k hF pi D.T hpi hK X m D N' v ω r l Φ φ hX hD rfl hN hty hl hΦ hφ).2

def IsEigenformList (X : Ce ka K) (D : WeightData ka K Om k) (N' : B.HDiv X.kb X.L) (sq : Om) (Φ₀ : ExtendedMatrixFamily X k → Om) {n : ℕ} (A : Fin n → Sat X.kb X.L Om) : Prop :=
  (∀ A' : Sat X.kb X.L Om, HeckeEigenspace X D N' sq A' ≠ ⊥ ↔ ∃ i, ∀ V, N' V = 0 → A' V = A i V) ∧ (∀ i i', (∀ V, N' V = 0 → A i V = A i' V) → i = i') ∧
  ∀ r l Φ, IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ → trc X (CuspFormSpan X D N' fun _ => True) (Rop X N' (kr l Φ)) = ∑ i, trc X (HeckeEigenspace X D N' sq (A i)) (Rop X N' Φ₀) * (l.map (ev k sq (A i))).prod

theorem spectral_trace_identity (hKt : BaseChangeHypotheses₂) (hSC : MapsToCuspFormsBothSides) {gen K0 om} {ψ : AddChar ka Om} (hF : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {pi : P ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    {D : WeightData ka K Om (k + 1)} (hK : ∀ z ∈ D.T, K0 z = 0) (hD : D.IsValidWeightData) (hb : 1 ≤ D.b) {m v ω} (hty : TyS om ψ pi m D v ω) (X : Ce ka K) (hX : X.IsValidConstantExtension) {N'} (hN : IsPullbackDivisor X D.N N')
    (hco : Nat.Coprime X.n D.b) {sq sq' : Om} (hs : sq ^ 2 = Nat.card ka) (hs' : sq' ^ 2 = Nat.card X.kb) {Φ₀ Φ₀'} (h0 : IsShiftedBaseKernel (one ka K) D 0 Φ₀) (h0' : IsShiftedBaseKernel X D 0 Φ₀')
    {n n' : ℕ} {A : Fin n → Sat ka K Om} {A' : Fin n' → Sat X.kb X.L Om} (hA : IsEigenformList (one ka K) D D.N sq Φ₀ A) (hA' : IsEigenformList X D N' sq' Φ₀' A')
    (T₀ : Finset {x // x ∉ D.T}) (V : {x // x ∉ D.T} → P X.kb X.L) (hV : ∀ x, liesOverPlace₄ X x.1 (V x)) (j : {x // x ∉ D.T} → ℕ) :
    ∑ i, trc X (HeckeEigenspace X D N' sq' (A' i)) (Rop X N' Φ₀') * ∏ x ∈ T₀, ev (k + 1) sq' (A' i) (V x, ((j x + 1 : ℕ) : ℤ)) =
    ∑ i, trc (one ka K) (HeckeEigenspace (one ka K) D D.N sq (A i)) (Rop (one ka K) D.N Φ₀) * ∏ x ∈ T₀, ev (k + 1) sq (A i) (x.1, ((X.n / Nat.gcd X.n x.1.deg * (j x + 1) : ℕ) : ℤ)) := by
  obtain ⟨-, hE0, -, -, -, -, hWL, -, hCNT, -, hIR, hS0, -, hTW, -⟩ := hKt
  have := hF.2.2.1
  have := hF.2.2.2.1
  obtain ⟨h1, hn, -, -, -, hu, hx⟩ := hE0 ka K X Om 1 hX le_rfl
  let f' : {x // x ∉ D.T} → P X.kb X.L × ℤ := fun x => (V x, ((j x + 1 : ℕ) : ℤ))
  let f : {x // x ∉ D.T} → P ka K × ℤ := fun x => (x.1, ((X.n / Nat.gcd X.n x.1.deg * (j x + 1) : ℕ) : ℤ))
  have hf : ∀ x, (f x).2 * (f x).1.deg = (f' x).2 * X.n * (f' x).1.deg := fun x => by
    have e := ((hx x.1).2.1 _ (hV x)).1
    have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_left X.n x.1.deg)
    simp only [f, f']
    generalize X.n / Nat.gcd X.n x.1.deg = a at *
    generalize Nat.gcd X.n x.1.deg = g at *
    rw [← e, ← e2]; push_cast; ring
  have hdl : dl (T₀.toList.map f) = X.n * dl (T₀.toList.map f') := by
    simp only [dl, List.map_map, Function.comp_def, Finset.sum_map_toList, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by linear_combination hf x
  have p' : ∀ B, ((T₀.toList.map f').map (ev (k + 1) sq' B)).prod = ∏ x ∈ T₀, ev (k + 1) sq' B (f' x) := fun B => by
    rw [List.map_map, Finset.prod_map_toList]; rfl
  have p : ∀ B, ((T₀.toList.map f).map (ev (k + 1) sq B)).prod = ∏ x ∈ T₀, ev (k + 1) sq B (f x) := fun B => by
    rw [List.map_map, Finset.prod_map_toList]; rfl
  change ∑ i, _ * ∏ x ∈ T₀, ev (k + 1) sq' (A' i) (f' x) = ∑ i, _ * ∏ x ∈ T₀, ev (k + 1) sq (A i) (f x)
  simp only [← p, ← p']
  by_cases hd : (D.b : ℤ) ∣ dl (T₀.toList.map f')
  · obtain ⟨r, hr⟩ := hd
    have l' : IsLegListOffPlaces X D r (T₀.toList.map f') := ⟨hr, fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact ⟨by simp only [f']; omega, fun y hy e => x.2 (((hu (V x)).1.unique e (hV x)) ▸ hy)⟩⟩
    have l0 : IsLegListOffPlaces (one ka K) D (X.n * r) (T₀.toList.map f) := ⟨by rw [hdl, hr]; ring, fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      refine ⟨?_, fun y hy e => x.2 ((show x.1 = y from Subtype.ext e) ▸ hy)⟩
      have := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left X.n x.1.deg)) (Nat.gcd_pos_of_pos_left _ hn)
      simp only [f]; positivity⟩
    obtain ⟨Φ', hΦ'⟩ := (hWL ka K X Om (k + 1) hX (by omega) ‹_› D N' hD hN).2 r
    obtain ⟨Φ, hΦ⟩ := (hWL ka K (one ka K) Om (k + 1) h1 (by omega) ‹_› D D.N hD (pb_one_self _)).2 (X.n * r)
    have s' := sum_trace_eq_cuspFormSpan_trace hIR hSC hS0 hF hpi hK hD hty X hX hN l' hΦ'
    have s := sum_trace_eq_cuspFormSpan_trace hIR hSC hS0 hF hpi hK hD hty (one ka K) h1 (pb_one_self _) l0 hΦ
    have c := hCNT ka K X Om (k + 1) hX (by omega) ‹_› D N' hD hN r (T₀.toList.map fun x => (f' x, f x)) Φ' Φ
    simp only [List.map_map, Function.comp_def] at c
    rw [← hA'.2.2 r _ Φ' l' hΦ', ← s'.2]
    refine (c l' (T₀.nodup_toList.map Subtype.val_injective) (fun a ha => ?_) hΦ' hΦ s'.1 s.1).trans (s.2.trans (hA.2.2 _ _ Φ l0 hΦ))
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨hV x, hf x⟩
  · rw [trace_sum_eq_zero_of_not_dvd hTW X hX (by omega) D N' hD hN hb hs' h0' hA'.1 hA'.2.1 _ (fun a ha => ?_) hd]
    · refine (trace_sum_eq_zero_of_not_dvd hTW (one ka K) h1 (by omega) D D.N hD (pb_one_self _) hb hs h0 hA.1 hA.2.1 _ (fun a ha => ?_) fun e => hd ?_).symm
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
        exact hD.2.2.2.1 _ x.2
      · rw [hdl] at e
        exact (Nat.isCoprime_iff_coprime.2 hco.symm).dvd_of_dvd_mul_left e
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact (hN _ _ (hV x)).trans (hD.2.2.2.1 _ x.2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
