import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.PerfectRingDescent
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open Good

theorem extend_char {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (χ : AddChar A ℂ) (h : ∀ a, φ a = 0 → χ a = 1) :
    ∃ η : AddChar B ℂ, ∀ a, η (φ a) = χ a := by
  have : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {m} hm x =>
    let ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq x.toMul.1 (Nat.pos_of_ne_zero hm)
    ⟨.ofMul (x.toMul.ofPow y hm e), Units.ext e⟩
  have := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨η, hη⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom _ (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift _ (.mk' (fun t => .ofMul (χ.val_isUnit t).unit) fun s t => Units.ext (χ.map_add_eq_mul s t)) fun a e => Units.ext (h a e))
  exact ⟨⟨fun z => (η z).toMul.1, by simp, by simp⟩, fun a => congrArg (fun f : A ⧸ φ.ker →+ Additive ℂˣ => (f a).toMul.1) hη⟩

section
variable {J : Type} [Fintype J] (L : Submodule ℤ (J → ℂ)) (H : Matrix J J ℂ) (m : ℕ) (χ : AddChar (J → ℂ) ℂ)

def Eig : Submodule ℂ ((J → ℂ) → ℂ) where
  carrier := {f | f ∈ N L (m ^ 2 • H) ∧ ∀ t, m • t ∈ L → ∀ z, phase H (m • z) (m • t) * f (z + t) = χ t * f z}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun t h z => by simp only [Pi.add_apply, mul_add, a.2 t h, b.2 t h]⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, fun t h z => by simp only [Pi.smul_apply, mul_smul_comm, a.2 t h]⟩

variable {L H m χ} {f g : (J → ℂ) → ℂ} {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem eig_sc (o : IsPol L H) (h : f ∈ N L H) (m) : (fun z => f (m • z)) ∈ Eig L H m 1 :=
  ⟨N_sc h m, fun t ht z => by simp only [smul_add, ← N_period o h ht, AddChar.one_apply, one_mul]⟩

theorem eig_div (hf : f ∈ Eig L H m χ) (hg : g ∈ Eig L H m 1) {t} (ht : m • t ∈ L) (z) : f (z + t) / g (z + t) = χ t * (f z / g z) := by
  rw [← mul_div_mul_left _ _ (c := phase H (m • z) (m • t)) (Complex.exp_ne_zero _), hf.2 t ht, hg.2 t ht, AddChar.one_apply, one_mul, mul_div_assoc]

theorem exists_eig (Y : Hyp L ι) (h : IsPol L H) (hm : m ≠ 0) (hχ : ∀ l ∈ L, χ l = 1) (s : Finset (J → ℂ)) (hs : ∀ z ∈ s, z ∈ tor L) :
    ∃ f ∈ Eig L (2 • H) m χ, (∀ z ∈ tor L, ‖ι (f z)‖ ≤ 1) ∧ ∀ z ∈ s, ‖ι (f z)‖ = 1 := by
  have h2 := h.nsmul two_ne_zero
  obtain ⟨a, ta, ha⟩ := exists_torsion h hm χ hχ
  obtain ⟨_, ⟨⟨θ, hθ, rfl⟩, le⟩, u⟩ := Y.unit_two h (s.image (m • · + a)) (Finset.forall_mem_image.2 fun z hz => add_mem (nsmul_mem (hs z hz) m) ta)
  let η := shift (2 • H) a θ
  have eig (t) (ht : m • t ∈ L) : shift (2 • H) (m • t) η = χ t • η := by rw [Th.shift_comm h2.pos.1, hθ.2 _ ht, ha t ht]
  have nm (z) (hz : z ∈ tor L) : ‖ι (normalisedValue (2 • H) η (m • z))‖ = _ := v_shift h2 (nsmul_mem hz m) ta
  refine ⟨fun y => normalisedValue (2 • H) η (m • y), ⟨⟨Model.sc m η, ⟨fun y => ?_, fun l hl => ?_⟩, funext fun _ => Model.normalizedValue_sc_eq_smul⟩, fun t ht z => ?_⟩,
    fun z hz => (nm z hz).trans_le (le _ (add_mem (nsmul_mem hz m) ta)), fun z hz => (nm z (hs z hz)).trans (u _ (Finset.mem_image_of_mem _ hz))⟩
  · exact AnalyticAt.comp (g := η) (Th.analytic_shift hθ.1 _) ((m • ContinuousLinearMap.id ℂ (J → ℂ)).analyticAt y)
  · rw [Model.shift_sc, eig l (nsmul_mem hl m), hχ l hl, one_smul]
  · dsimp only; rw [smul_add, ← normalizedValue_shift h2.pos.1, eig t ht, normalisedValue_smul]

omit [Fintype J] in
theorem inv_nsmul (hm : m ≠ 0) (z : J → ℂ) : (m : ℂ)⁻¹ • m • z = z := by rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by simpa)]

theorem eig_pow (o : IsPol L H) {r : ℕ} (r0 : r ≠ 0) (hm : m ≠ 0) (hχ : ∀ l ∈ L, χ l = 1) (h : f ∈ Eig L H (r * m) χ) :
    (fun z => f ((m : ℂ)⁻¹ • z) ^ m) ∈ N L (m • r ^ 2 • H) := by
  have sur (z : J → ℂ) : ∃ y, m • y = z := ⟨(m : ℂ)⁻¹ • z, by rw [smul_comm, inv_nsmul hm]⟩
  obtain ⟨η, an, e⟩ : ∃ η, (∀ z, AnalyticAt ℂ η z) ∧ ∀ z, normalisedValue (r ^ 2 • H) η (m • z) = f z := by
    obtain ⟨θ, hθ, rfl⟩ := h.1
    refine ⟨fun z => θ ((m : ℂ)⁻¹ • z), fun z => (hθ.1 _).comp (by fun_prop), fun z => ?_⟩
    rw [← Model.normalizedValue_sc_eq_smul, smul_smul, ← mul_pow, mul_comm]
    exact congrArg (normalisedValue _ · z) (funext fun y => congrArg θ (inv_nsmul hm y))
  refine ⟨η ^ m, ⟨fun z => (an z).pow m, fun l hl => ?_⟩, funext fun z => ?_⟩; swap
  · obtain ⟨z, rfl⟩ := sur z; rw [normalisedValueMap_apply, normalisedValue_pow, e, inv_nsmul hm]
  obtain ⟨t, rfl⟩ := sur l
  refine normalisedValueMap_injective (m • r ^ 2 • H) (funext fun z => ?_)
  obtain ⟨z, rfl⟩ := sur z
  have := congrArg (· ^ m) (h.2 t (by rw [mul_smul]; exact nsmul_mem hl r) z)
  simp only [mul_pow, ← χ.map_nsmul_eq_pow, hχ _ hl, one_mul] at this
  rw [normalisedValueMap_apply, normalisedValueMap_apply, normalizedValue_shift ((o.nsmul (pow_ne_zero 2 r0)).nsmul hm).pos.1, ← smul_add, normalisedValue_pow, normalisedValue_pow, e, e, ← this]
  simp only [phase, ← Complex.exp_nat_mul, herm_nsmul, herm_nsmul_left, herm_nsmul_right, Complex.mul_im, Complex.natCast_im, Complex.natCast_re]
  congr 2; push_cast; ring

end

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {f : (n × X.Φ → ℂ) → ℂ} {m : ℕ} {χ : AddChar (n × X.Φ → ℂ) ℂ}
local notation "𝐋" => stdLat (CMTypeData.Φ X) n

theorem etale_of_le {y : k} (h : ∀ σ ∈ X.Φ, ‖X.ι (σ y)‖ ≤ 1) : cl (fun _ => y) ∈ Off n X.conn := by
  rintro w ⟨σ, m, i⟩
  obtain ⟨a, b, ha, e⟩ : ∃ a b : 𝓞 k, a ∉ w.asIdeal ∧ y * a = b := by
    obtain ⟨a, d, e | e⟩ := w.exists_primeCompl_mul_eq_or_mul_eq y
    · exact ⟨d, a, d.2, e⟩
    refine ⟨a, d, fun ha => d.2 ((i _).2 ?_), e⟩
    rw [← show y * a = d.1 from e, mul_comm, map_mul, map_mul]; exact (nmul le_rfl (h σ m)).trans_lt ((i a).1 ha)
  exact ⟨a, ha, by rw [← map_smul]; exact cl_eq_zero.2 ⟨fun _ => b, funext fun _ => e.symm.trans (mul_comm _ _)⟩⟩

variable (hX : X.mixed = ∅)
include hX

theorem split (q : Tor k n) (hm : m ≠ 0) : ∃ e ∈ Off n X.conn, ∃ a, IsMul X a ∧ ∃ (_ : Fintype (Ker X n a)) (t : Ker X n a), m • e + t = q := by
  classical
  obtain ⟨x, rfl⟩ := levelProj_surjective X one_ne_zero q
  have ie (w) : idem X.conn w = if w ∈ X.conn then 1 else 0 := rfl
  have M : Mult X (zmultiplesHom _ (idem X.conn • x)) := by
    refine ⟨fun j i w hw => show j • (idem X.conn w * x i w) = 0 by rw [ie, if_neg (by simpa [hX] using hw), zero_mul, zsmul_zero], fun m => ?_⟩
    obtain ⟨j, j0, z⟩ := (rep_pt X (pr X m (idem X.conn • x))).tor
    simp only [zmultiplesHom_apply, map_zsmul]
    exact (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨j, Nat.pos_of_ne_zero j0, ((rep_pt X _).nsmul j).unique (rep_zero.2 z)⟩).finite_zmultiples
  obtain ⟨a, ha, i, φ, e⟩ := M.exists_ker 1
  refine ⟨_, levelProj_mem_off_of_mem_zeroAt X (x := x - idem X.conn • x) (fun i w hw => show x i w - idem X.conn w * x i w = 0 by simp [ie, hw]) (1 * m), a, ha, i, φ 1, ?_⟩
  rw [((rep_pt X _).nsmul m).unique (rep_nsmul_levelProj_mul X hm 1 _), ← e]; simp

variable (hχ : ∀ z q, Rep X z q → q ∈ Off n X.conn → χ z = 1)
include hχ

theorem Acts.eig {σ τ} (A : Acts H σ τ) (hm : m ≠ 0) (hf : f ∈ Eig 𝐋 H m χ) : ∃ f' ∈ Eig 𝐋 H m χ, ∀ x ∈ two 𝐋, f' x = σ (f x) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : AddChar (Tor k n) ℂ, ∀ {z q}, Rep X z q → χ z = ξ q := by
    have e {z q} (h : Rep X z q) : χ z = χ (pt X q) :=
      eq_of_div_eq_one (by rw [← χ.map_sub_eq_div]; exact hχ _ 0 (rep_zero.2 ((rep_pt X q).iff.1 h)) (zero_mem _))
    exact ⟨⟨fun q => χ (pt X q), hχ _ 0 (rep_pt X 0) (zero_mem _), fun q r => by rw [← e ((rep_pt X q).add (rep_pt X r)), χ.map_add_eq_mul]⟩, e⟩
  have sur {z} (hz : z ∈ tor 𝐋) : ∃ q, Rep X z (τ q) ∧ σ (ξ q) = χ z := by
    obtain ⟨q, R⟩ := exists_rep hz
    obtain ⟨e, he, a, ha, _, t, rfl⟩ := split hX q one_ne_zero
    obtain ⟨ε, e1, e2⟩ := A.mult ha
    obtain ⟨t, rfl⟩ := ε.surjective t
    rw [one_smul] at R
    refine ⟨e + t, by rwa [map_add, A.etale he, ← e1], ?_⟩
    rw [hξ R, ξ.map_add_eq_mul, ξ.map_add_eq_mul, ← hξ (rep_pt X e), hχ _ e (rep_pt X e) he, one_mul, one_mul]
    exact e2 (ξ.compAddMonoidHom (Ker X n a).subtype.toAddMonoidHom) t
  have o := A.pol.nsmul (pow_ne_zero 2 hm)
  obtain ⟨f', hf', ef⟩ := A.conj _ f hf.1
  obtain ⟨d, hd, d', hd', ne, ed⟩ : ∃ d ∈ Eig 𝐋 H m 1, ∃ d' ∈ Eig 𝐋 H m 1, (∀ z ∈ tor 𝐋, d z ≠ 0) ∧ ∀ x ∈ two 𝐋, d' x = σ (d x) := by
    obtain ⟨d, hd, ne⟩ := N_generic A.pol
    obtain ⟨d', hd', e⟩ := A.conj 1 d (by rwa [one_smul])
    rw [one_smul] at hd'
    exact ⟨_, eig_sc A.pol hd m, _, eig_sc A.pol hd' m, fun z h => ne _ (nsmul_mem h m), fun z h => e _ (nsmul_mem h m)⟩
  refine ⟨f', ⟨hf', fun t ht => congrFun (N_ext o ?_ (Submodule.smul_mem _ (χ t) hf') fun z hz => ?_)⟩, ef⟩
  · obtain ⟨θ, h1, h2, h3⟩ := tw_add A.pol (pow_ne_zero 2 hm) hf' t
    rw [show m ^ 2 • t = m • m • t by rw [sq, mul_smul]] at h2 h3
    refine ⟨θ, ⟨h1, fun l hl => ?_⟩, funext fun z => (h3 z).trans (by simp only [phase, herm_nsmul_left, herm_nsmul_right])⟩
    obtain ⟨j, e⟩ := A.pol.even l hl _ (nsmul_mem ht m)
    rw [h2 l hl, Th.heisenbergCommutator_eq_one_iff.2 ⟨2 * j, by rw [e]; simp⟩, one_smul]
  obtain ⟨q, Q, -⟩ := sur (two_le hz)
  obtain ⟨r, R, c⟩ := sur (z := t) ⟨m, hm, ht⟩
  have r0 : m • r = 0 := A.inj (by rw [map_nsmul, map_zero]; exact (R.nsmul m).unique (rep_zero.2 ht))
  have := congrArg σ (eig_div hf hd (rep_zero.1 (r0 ▸ (rep_pt X r).nsmul m)) (pt X q))
  have cj := A.rat_eq hf.1 hf' hd.1 hd'.1 ef ed
  have nz : d' z ≠ 0 := fun h => by
    simpa [rat, ne _ (rep_pt X q).tor, h] using (A.rat_eq hd.1 hd'.1 hd.1 hd'.1 ed ed q).trans (Q.ratio o hd'.1 hd'.1).symm
  rwa [((rep_pt X q).add (rep_pt X r)).ratio o hf.1 hd.1, ← rat, map_mul, cj, cj, map_add, ← (Q.add R).ratio o hf' hd'.1, ← Q.ratio o hf' hd'.1,
    hξ (rep_pt X r), c, ← mul_div_mul_left _ _ (c := phase H (m • z) (m • t)) (Complex.exp_ne_zero _), hd'.2 t ht, AddChar.one_apply, one_mul,
    ← mul_div_assoc, div_left_inj' nz] at this

theorem rational_eig (o : IsPol 𝐋 H) (hm : m ≠ 0) (s : Finset _) (hs : ∀ z ∈ s, z ∈ tor 𝐋) :
    ∃ f ∈ Eig 𝐋 (2 • H) m χ, (∀ z ∈ tor 𝐋, ‖X.ι (f z)‖ ≤ 1) ∧ (∀ z ∈ s, ‖X.ι (f z)‖ = 1) ∧ f 0 = 1 ∧
      ∀ σ τ, Acts (2 • H) σ τ → ∀ x ∈ two 𝐋, f x = σ (f x) := by
  have hs := (Finset.forall_mem_insert 0 s (· ∈ tor 𝐋)).2 ⟨zero_mem _, hs⟩
  obtain ⟨g, hg, g1, gu⟩ := exists_eig (hyp X n) o hm (fun l h => hχ l 0 (rep_zero.2 h) (zero_mem _)) _ hs
  obtain ⟨r, x, b, mem, dual, eq⟩ := (hyp X n).exists_basis ((o.nsmul two_ne_zero).nsmul (pow_ne_zero 2 hm)) (W := Eig 𝐋 (2 • H) m χ) fun _ h => h.1
  choose d hd lt using fun i => exists_per' X (g1 _ (two_le (mem i).1))
  obtain ⟨f, hf, e⟩ : ∃ f ∈ Eig 𝐋 (2 • H) m χ, ∀ z, f z = ∑ i, d i * b i z :=
    ⟨∑ i, d i • b i, sum_mem fun i _ => Submodule.smul_mem _ _ (mem i).2.1, by simp⟩
  have near (z) (hz : z ∈ tor 𝐋) : ‖X.ι (g z) - X.ι (f z)‖ < 1 := by
    rw [eq g hg, e]; simp only [map_sum, map_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => padicComplex_norm_add_lt) (by simp) fun i _ => (nmul le_rfl ((mem i).2.2 z hz)).trans_lt (lt i)
  have u (z hz) := norm_eq_one_of_norm_sub_lt_one (near z (hs z hz)) (gu z hz)
  rw [Finset.forall_mem_insert] at u
  refine ⟨(f 0)⁻¹ • f, Submodule.smul_mem _ _ hf, fun z hz => by simpa [u.1] using nle (norm_sub_le_symm₂ (near z hz).le) (g1 z hz),
    by simpa [u.1] using u.2, inv_mul_cancel₀ fun h => by simp [h] at u, fun σ τ A => ?_⟩
  suffices h : ∀ z ∈ two 𝐋, σ (f z) = f z from fun z hz => by simp [h z hz, h 0 (zero_mem _)]
  intro z hz
  rw [e, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨b', hb, c⟩ := A.eig hX hχ hm (mem i).2.1
  rw [map_mul, inert_per A.inert (hd i), ← c z hz, eq b' hb]; simp [c _ (mem _).1, dual]

theorem char_witt {r : ℕ} (r0 : r ≠ 0) (s : Finset _) (hs : ∀ z ∈ s, z ∈ tor 𝐋) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Chart X.ι 𝐋) (G : _), c.IsFn G ∧ (∀ z ∈ s, z ∈ c.tube) ∧ (∀ t, r • t ∈ 𝐋 → G t = χ t) ∧
      ∀ z ∈ c.tube, ∀ q ∈ Off n X.conn, Rep X z q → ∃ w ∈ Witt p, ‖X.ι (G z) - w‖ ≤ ε := by
  obtain ⟨⟨H, _, o, _⟩, -⟩ := X.exists_chart (X.isLevel_std (n := n)) ∅ ∅ ∅ (by simp) (by simp)
  have o2 := o.nsmul two_ne_zero
  obtain ⟨K, ϖ, D, -⟩ := exists_def o2 (zero_mem _)
  obtain ⟨m, hm, pw⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∀ c ∈ K, ‖X.ι c‖ ≤ 1 → ∃ w ∈ Witt p, ‖X.ι c ^ m - w‖ ≤ ε := by
    obtain ⟨j, l⟩ := (D.small.tendsto.eventually_le_const hε).exists
    exact ⟨p ^ j, NeZero.ne _, fun c a b => let ⟨t, h, e⟩ := D.digit a b
      ⟨_, pow_mem (h.map X.ι).mem_witt _, (D.small.pow e (h.map X.ι).norm_le j).trans l⟩⟩
  have dv {z} (h : z ∈ tor 𝐋) : (m : ℂ)⁻¹ • z ∈ tor 𝐋 := by obtain ⟨y, hy, rfl⟩ := tor_div h hm; rwa [inv_nsmul hm]
  obtain ⟨f, hf, f1, -, f0, ef⟩ := rational_eig hX hχ o (mul_ne_zero r0 hm) ∅ (by simp)
  obtain ⟨g, hg, g1, gu, g0, eg⟩ := rational_eig (χ := 1) hX (fun _ _ _ _ => rfl) o (mul_ne_zero r0 hm) (s.image ((m : ℂ)⁻¹ • ·))
    (Finset.forall_mem_image.2 fun z hz => dv (hs z hz))
  have F := eig_pow o2 r0 hm (fun l h => hχ l 0 (rep_zero.2 h) (zero_mem _)) hf
  have G := eig_pow o2 r0 hm (fun _ _ => rfl) hg
  have o3 := (o2.nsmul (pow_ne_zero 2 r0)).nsmul hm
  generalize m • r ^ 2 • 2 • H = H' at F G o3
  obtain ⟨θ₁, h1, (e1 : normalisedValue H' θ₁ = _)⟩ := id F
  obtain ⟨θ, h0, (e0 : normalisedValue H' θ = _)⟩ := id G
  refine ⟨⟨H', θ, o3, h0, e0 ▸ fun z hz => (complexPadicIntegers X.ι).pow_mem (g1 _ (dv hz)) m⟩, fun z => f ((m : ℂ)⁻¹ • z) ^ m / g ((m : ℂ)⁻¹ • z) ^ m,
    ⟨1, θ₁, by rw [one_smul]; exact ⟨h1, e1 ▸ fun z hz => (complexPadicIntegers X.ι).pow_mem (f1 _ (dv hz)) m⟩, fun z _ => ?_⟩,
    fun z hz => ⟨hs z hz, ?_⟩, fun t ht => ?_, fun z hz q hq R => ?_⟩ <;> dsimp only
  · rw [pow_one, ← normalizedValue_div (H := H') (θ := θ₁), e0, e1]
  · rw [e0, map_pow, norm_pow, gu _ (Finset.mem_image_of_mem _ hz), one_pow]
  · have e : m • (m : ℂ)⁻¹ • t = t := by rw [smul_comm, inv_nsmul hm]
    rw [← div_pow, ← zero_add (_ • t), eig_div hf hg (by rwa [mul_smul, e]), f0, g0, div_one, mul_one, ← χ.map_nsmul_eq_pow, e]
  obtain ⟨e, he, a, -, -, t, rfl⟩ := split hX q hm
  rw [off_eq_zero ((Submodule.add_mem_iff_right _ (nsmul_mem he m)).1 hq) t.2.1, add_zero] at R
  have per := R.iff.1 ((rep_pt X e).nsmul m)
  have u := (N_norm (f := normalisedValue H' θ) o3 ⟨θ, h0, rfl⟩ R.tor per).trans hz.2
  simp only [e0, inv_nsmul hm, map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm] at u
  rw [← N_ratio o3 F G per, inv_nsmul hm, ← div_pow, map_pow]
  exact pw (rat f g e) (D.fix _ fun σ τ A => by rw [A.rat_eq hf.1 hf.1 hg.1 hg.1 (ef σ τ A) (eg σ τ A), A.etale he])
    ((IsUnitAtTorsionPoint.norm_rat u f).trans_le (f1 _ (rep_pt X e).tor))

end ArtinSoluble.Z.K.WittRigidity
