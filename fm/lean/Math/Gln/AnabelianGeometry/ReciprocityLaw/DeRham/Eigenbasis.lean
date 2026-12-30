import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Sums
open Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {P : DeRhamRing p} {τ τ' : LocalRep p N}

theorem weight_eq (tate : AxSenTate p) {u v : ℤ} {c : ℂ_[p]} (hc : c ≠ 0)
    (h : ∀ᶠ g : LocalGroup p in 𝓝 1, cyclotomic g ^ u • act g c = cyclotomic g ^ v • c) :
    u = v := by
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 h
  by_contra huv
  refine hc (tate.twisted G (-v + u) c (by omega) fun g hg => ?_)
  rw [zpow_add₀ (cyclotomic_ne_zero g), mul_smul, hG g hg, _root_.zpow_neg,
    inv_smul_smul₀ (zpow_ne_zero _ (cyclotomic_ne_zero g))]

theorem exists_scalar_lift (tate : AxSenTate p) (lifting : Lifting P) {u v : ℤ} {c : ℂ_[p]}
    (h : ∀ᶠ g : LocalGroup p in 𝓝 1, cyclotomic g ^ u • act g c = cyclotomic g ^ v • c) :
    ∃ b, P.θ b = c ∧
      ∀ᶠ g : LocalGroup p in 𝓝 1, cyclotomic g ^ u • P.gal g b = cyclotomic g ^ v • b := by
  obtain rfl | hc := eq_or_ne c 0
  · exact ⟨0, by simp⟩
  obtain rfl := weight_eq tate hc h
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 h
  obtain ⟨b, rfl⟩ := P.θ_surjective c
  have hτ : IsHodgeTate (fun _ => 1 : LocalRep p 1) := eq_top_iff.2 fun x _ => by
    rw [show x = x 0 • 1 from funext fun i => by simp [Fin.eq_zero i]]
    refine Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact Eventually.of_forall fun g => funext (Fin.forall_fin_one.2 (by simp [action]))
  obtain ⟨y, hy, hfix⟩ := lifting.lift 1 G (fun _ => 1) 0 (fun _ => b)
    ⟨rfl, by simp, continuousOn_const⟩ hτ fun g hg => by
      have := smul_right_injective _ (zpow_ne_zero u (cyclotomic_ne_zero g)) (hG g hg)
      simp [DeRhamRing.action, ← P.θ_eq_zero, P.θ_gal, this]
  refine ⟨y 0, by simpa [← P.θ_eq_zero, sub_eq_zero] using hy 0,
    eventually_nhds_one_iff.2 ⟨G, fun g hg => congrArg _ ?_⟩⟩
  simpa [DeRhamRing.action] using congrFun (hfix g hg) 0

variable (P τ) in
def IsEigenvector (w : ℤ) (x : Fin N → P.B) : Prop :=
  ∀ᶠ g in 𝓝 1, P.action τ g x = cyclotomic g ^ w • x

theorem IsEigenvector.reduce {w : ℤ} {x : Fin N → P.B} (h : IsEigenvector P τ w x) :
    ∀ᶠ g in 𝓝 1, action τ g (P.θ ∘ x) = cyclotomic g ^ w • (P.θ ∘ x) :=
  h.mono fun g hg => by simpa using congrArg (P.θ ∘ ·) hg

theorem IsEigenvector.of_t_smul {w : ℤ} {x : Fin N → P.B} (h : IsEigenvector P τ w (P.t • x)) :
    IsEigenvector P τ (-1 + w) x :=
  h.mono fun g hg => by
    rw [P.action_smul, P.gal_t, smul_assoc, smul_comm _ P.t, smul_comm _ P.t] at hg
    rw [zpow_add₀ (cyclotomic_ne_zero g), mul_smul, ← smul_right_injective _ P.t_ne_zero hg]
    simp

theorem IsEigenvector.exists_eq_sum_add (tate : AxSenTate p) (lifting : Lifting P) {ι : Type}
    [Fintype ι] {y : ι → Fin N → P.B} {w : ι → ℤ} (hy : ∀ i, IsEigenvector P τ (w i) (y i))
    (hli : LinearIndependent ℂ_[p] fun i => P.θ ∘ y i) {v : ℤ} {x : Fin N → P.B}
    (hx : IsEigenvector P τ v x)
    (hmem : P.θ ∘ x ∈ Submodule.span ℂ_[p] (Set.range fun i => P.θ ∘ y i)) :
    ∃ (b : ι → P.B) (x' : Fin N → P.B), IsEigenvector P τ (-1 + v) x' ∧
      x = ∑ i, b i • y i + P.t • x' := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  have key : ∀ᶠ g : LocalGroup p in 𝓝 1,
      ∀ i, cyclotomic g ^ w i • act g (c i) = cyclotomic g ^ v • c i := by
    filter_upwards [hx.reduce, eventually_all.2 fun i => (hy i).reduce] with g hx hy
    refine Fintype.linearIndependent_iffₛ.1 hli _ _ ?_
    simpa only [← hc, action_sum, action_smul, hy, Finset.smul_sum, smul_assoc,
      smul_comm (act g _)] using hx
  choose b hb hgal using fun i => exists_scalar_lift tate lifting (eventually_all.1 key i)
  choose x' hx' using fun k => (P.θ_eq_zero ((x - ∑ i, b i • y i) k)).1 <| by
    simpa [hb, sub_eq_zero] using (congrFun hc k).symm
  replace hx' : x - ∑ i, b i • y i = P.t • x' := funext hx'
  refine ⟨b, x', .of_t_smul ?_, eq_add_of_sub_eq' hx'⟩
  filter_upwards [hx, eventually_all.2 hy, eventually_all.2 hgal] with g hx hy hgal
  rw [← hx', P.action_sub, P.action_sum, hx, smul_sub, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [P.action_smul, hy, smul_comm, ← smul_assoc, hgal, smul_assoc]

variable (P τ) in
def invariants : Set (Fin N → P.F) := {d | ∀ᶠ g in 𝓝 1, ∀ i, ∑ j, τ g i j • P.galField g (d j) = d i}

theorem exists_isEigenvector {d : Fin N → P.F} (hd : d ∈ invariants P τ) :
    ∃ (n : ℕ) (x : Fin N → P.B), IsEigenvector P τ n x ∧ P.incl ∘ x = P.incl P.t ^ n • d := by
  have hden (i) : ∀ᶠ n : ℕ in atTop, ∃ b, P.incl b = P.incl P.t ^ n * d i := by
    obtain ⟨m, b, hb⟩ := P.exists_incl (d i)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨P.t ^ (n - m) * b, by rw [map_mul, ← hb, map_pow, ← mul_assoc, pow_sub_mul_pow _ hn]⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 hden).exists
  choose x hx using hn
  refine ⟨n, x, Eventually.mono hd fun g hg => funext fun i => P.incl_injective ?_, funext hx⟩
  have ht : P.galField g (P.incl P.t) = cyclotomic g • P.incl P.t := by
    rw [← P.incl_gal, P.gal_t, map_smul]
  simp only [DeRhamRing.action, map_sum, map_smul, P.incl_gal, hx, map_mul, map_pow, ht,
    Pi.smul_apply, zpow_natCast]
  rw [← hg i, ← smul_mul_assoc, Finset.mul_sum]
  simp only [_root_.smul_pow, mul_smul_comm]

theorem eq_zero_of_dotProduct (h : Submodule.span P.F (invariants P τ) = ⊤) {φ : Fin N → P.B}
    (hφ : ∀ w x, IsEigenvector P τ w x → x ⬝ᵥ φ = 0) : φ = 0 := by
  have key : (dotProductBilin P.F P.F).flip (P.incl ∘ φ) = 0 := LinearMap.ext_on h fun d hd => by
    obtain ⟨n, x, hx, hxd⟩ := exists_isEigenvector hd
    have : P.incl (x ⬝ᵥ φ) = (P.incl ∘ x) ⬝ᵥ (P.incl ∘ φ) := P.incl.toRingHom.map_dotProduct _ _
    simpa [hφ _ _ hx, hxd, map_eq_zero_iff _ P.incl_injective] using this.symm
  exact funext fun i => P.incl_injective (by simpa using LinearMap.congr_fun key (Pi.single i 1))

theorem exists_eigenbasis (tate : AxSenTate p) (lifting : Lifting P)
    (h : Submodule.span P.F (invariants P τ) = ⊤) :
    ∃ Y : Matrix (Fin N) (Fin N) P.B, IsUnit Y.det ∧ ∀ i, ∃ w, IsEigenvector P τ w (Y i) := by
  obtain ⟨ι, y, -, hspan, hli⟩ := exists_linearIndependent' ℂ_[p]
    fun x : {x // ∃ w, IsEigenvector P τ w x} => P.θ ∘ x.1
  have := hli.finite_of_isNoetherian
  have := Fintype.ofFinite ι
  choose w hw using fun i => (y i).2
  have hinj : Function.Injective (of fun i => (y i).1).mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun φ hφ => eq_zero_of_dotProduct h fun v x hx => ?_
    replace hφ (i) : (y i).1 ⬝ᵥ φ = 0 := congrFun hφ i
    refine P.eq_zero_of_forall_dvd fun n => ?_
    induction n generalizing v x with
    | zero => simp
    | succ n ih =>
      obtain ⟨b, x', hx', rfl⟩ := hx.exists_eq_sum_add tate lifting hw hli
        (hspan.ge (Submodule.subset_span ⟨⟨x, v, hx⟩, rfl⟩))
      simpa [sum_dotProduct, hφ, pow_succ'] using mul_dvd_mul_left P.t (ih _ _ hx')
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (card_le_of_injective P.B _ hinj)
  refine ⟨of fun i => (y (f i)).1, P.isUnit_iff.2 ?_, fun i => (y (f i)).2⟩
  rw [AlgHom.map_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  exact hli.comp f f.injective

theorem dotProduct_of_dual {R : Type} [CommRing R] [Algebra ℚ_[p] R]
    {M M' : Matrix (Fin N) (Fin N) ℚ_[p]} (h : M'ᵀ * M = 1) (x y : Fin N → R) :
    (fun i => ∑ j, M' i j • x j) ⬝ᵥ (fun i => ∑ j, M i j • y j) = x ⬝ᵥ y := by
  simp only [Algebra.smul_def]
  change (M'.map (algebraMap _ R) *ᵥ x) ⬝ᵥ (M.map (algebraMap _ R) *ᵥ y) = _
  rw [dotProduct_mulVec, vecMul_mulVec, ← transpose_map, ← Matrix.map_mul, h]
  simp

theorem isDeRham_of_dual (tate : AxSenTate p) (lifting : Lifting P)
    (hdual : ∀ g, (τ' g)ᵀ * τ g = 1) (h : Submodule.span P.F (invariants P τ') = ⊤)
    (hweights : Submodule.span ℂ_[p] {x | ∃ a : ℤ, (a = 0 ∨ a = 1) ∧
      ∀ᶠ g in 𝓝 1, action τ' g x = cyclotomic g ^ (-a) • x} = ⊤) : P.IsDeRham τ := by
  obtain ⟨Y, hY, hw⟩ := exists_eigenbasis tate lifting h
  choose w hw using hw
  have hpair (i k) : Y i ⬝ᵥ Y⁻¹.col k = if i = k then 1 else 0 :=
    congrFun₂ (mul_nonsing_inv Y hY) i k
  have hspan : Submodule.span P.B (Set.range Y⁻¹.col) = ⊤ := by
    rw [← range_mulVecLin, LinearMap.range_eq_top]
    exact fun x => ⟨Y *ᵥ x, by simp [hY]⟩
  refine eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun k => ?_)) hspan
  replace hpair (i) := hpair i k
  generalize Y⁻¹.col k = z at hpair
  have hz : IsEigenvector P τ (-w k) z := by
    filter_upwards [eventually_all.2 hw] with g hg
    refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det Y).2 hY) (funext fun i => ?_)
    have : P.action τ' g (Y i) ⬝ᵥ P.action τ g z = P.gal g (Y i ⬝ᵥ z) :=
      (dotProduct_of_dual (hdual g) _ _).trans (by simp [dotProduct])
    rw [hg, smul_dotProduct, ← eq_inv_smul_iff₀ (zpow_ne_zero _ (cyclotomic_ne_zero g))] at this
    change Y i ⬝ᵥ _ = Y i ⬝ᵥ _
    rw [this, dotProduct_smul, hpair]
    split_ifs with hik <;> simp [hik]
  obtain ⟨x, ⟨a, ha, hx⟩, hxz⟩ : ∃ x, (∃ a : ℤ, (a = 0 ∨ a = 1) ∧
      ∀ᶠ g in 𝓝 1, action τ' g x = cyclotomic g ^ (-a) • x) ∧ x ⬝ᵥ (P.θ ∘ z) ≠ 0 := by
    by_contra! h0
    have h0 : (dotProductBilin ℂ_[p] ℂ_[p]).flip (P.θ ∘ z) = 0 := LinearMap.ext_on hweights h0
    have : P.θ (Y k ⬝ᵥ z) = 0 :=
      (P.θ.toRingHom.map_dotProduct _ _).trans (LinearMap.congr_fun h0 (P.θ ∘ Y k))
    simp [hpair] at this
  have : 0 = -a + -w k := weight_eq tate hxz <| by
    filter_upwards [hx, hz.reduce] with g hx hz
    rw [zpow_zero, one_smul, zpow_add₀ (cyclotomic_ne_zero g), mul_smul, ← dotProduct_smul,
      ← smul_dotProduct, ← hx, ← hz, RingHom.map_dotProduct]
    exact (dotProduct_of_dual (hdual g) _ _).symm
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -w k) (by omega)
  exact ⟨n, by omega, by simpa only [IsEigenvector, hn, zpow_natCast] using hz⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Sums
