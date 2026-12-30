import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Statement
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.SubfieldCoordinates.BaseChangeMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzArtinCriticality

variable {K : Type} [Field K] [NumberField K]

abbrev ev (w : FinitePlaceType K) : FiniteAdeles₆ K →+* w.adicCompletion K := ArtinSoluble.Z.K.Ad.ev w

theorem ext {x y : (FiniteAdeles₆ K)ˣ} (h : ∀ w, x.val w = y.val w) : x = y :=
  Units.ext (ArtinSoluble.Z.K.Ad.ev_ext h)

theorem mul_apply (x y : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (x * y).val w = x.val w * y.val w := rfl

theorem one_apply (w : FinitePlaceType K) : (1 : (FiniteAdeles₆ K)ˣ).val w = 1 := rfl

theorem pow_apply (x : (FiniteAdeles₆ K)ˣ) (d : ℕ) (w : FinitePlaceType K) : (x ^ d).val w = x.val w ^ d := by
  rw [Units.val_pow_eq_pow_val]
  exact map_pow (ev w) _ d

variable (P : Finset (FinitePlaceType K))

def glue₀ (g : ∀ w : FinitePlaceType K, w.adicCompletion K) : FiniteAdeles₆ K :=
  ⟨fun w => if w ∈ P then g w else 1, (P.eventually_cofinite_notMem).mono fun w h => by
    simp only [h, if_false]; exact one_mem _⟩

theorem continuous_glue₀ : Continuous (glue₀ P) := by
  have le : cofinite ≤ 𝓟 ((P : Set (FinitePlaceType K))ᶜ) := le_principal_iff.2 P.eventually_cofinite_notMem
  let f (g : ∀ w : FinitePlaceType K, w.adicCompletion K) : RestrictedProduct (fun w : FinitePlaceType K => w.adicCompletion K)
      (fun w => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (𝓟 ((P : Set (FinitePlaceType K))ᶜ)) :=
    ⟨fun w => if w ∈ P then g w else 1, eventually_principal.2 fun w h => by
      have h' : w ∉ P := h
      simp only [h', if_false]; exact one_mem _⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun w => by
    by_cases h : w ∈ P
    · exact (continuous_apply w).congr fun g => (if_pos h).symm
    · exact continuous_const.congr fun g => (if_neg h).symm)
  exact ((RestrictedProduct.continuous_inclusion le).comp c).congr fun _ => rfl

def glue (g : ∀ w : FinitePlaceType K, (w.adicCompletion K)ˣ) : (FiniteAdeles₆ K)ˣ where
  val := glue₀ P fun w => g w
  inv := glue₀ P fun w => (g w)⁻¹.val
  val_inv := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_mul, map_one]
    show (if w ∈ P then _ else 1) * (if w ∈ P then _ else 1) = 1
    split_ifs <;> simp
  inv_val := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_mul, map_one]
    show (if w ∈ P then _ else 1) * (if w ∈ P then _ else 1) = 1
    split_ifs <;> simp

theorem glue_apply (g : ∀ w : FinitePlaceType K, (w.adicCompletion K)ˣ) (w : FinitePlaceType K) :
    (glue P g).val w = if w ∈ P then (g w).val else 1 := rfl

def cut (y : (FiniteAdeles₆ K)ˣ) : (FiniteAdeles₆ K)ˣ := glue P fun w => Units.map (ev w).toMonoidHom y

theorem cut_apply (y : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (cut P y).val w = if w ∈ P then y.val w else 1 := rfl

variable {P}

theorem cut_self {y : (FiniteAdeles₆ K)ˣ} (h : ∀ w, w ∉ P → y.val w = 1) : cut P y = y := ext fun w => by
  rw [cut_apply]; split_ifs with m; exacts [rfl, (h w m).symm]

variable (P)

theorem cut_pow (y : (FiniteAdeles₆ K)ˣ) (d : ℕ) : cut P (y ^ d) = cut P y ^ d := ext fun w => by
  simp only [cut_apply, pow_apply]; split_ifs <;> simp

def unit (b : K) : Kˣ := if h : b = 0 then 1 else Units.mk0 b h

theorem unit_val {b : K} (h : b ≠ 0) : (unit b : K) = b := by rw [unit, dif_neg h, Units.val_mk0]

def principalIdele₅ (b : Kˣ) : (FiniteAdeles₆ K)ˣ := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom b

theorem principalIdele_apply (b : Kˣ) (w : FinitePlaceType K) : (principalIdele₅ b).val w = algebraMap K (w.adicCompletion K) b := rfl

abbrev approach (y : (FiniteAdeles₆ K)ˣ) : Filter K := (𝓝 y.val).comap (algebraMap K (FiniteAdeles₆ K))

instance approach_neBot (y : (FiniteAdeles₆ K)ˣ) : (approach y).NeBot :=
  comap_neBot fun _ => ArtinSoluble.Z.K.denseRange_algebraMap.mem_nhds

theorem eventually_ne_zero (y : (FiniteAdeles₆ K)ˣ) : ∀ᶠ b in approach y, b ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 K)
  let w : FinitePlaceType K := ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩
  have t : Tendsto (fun b : K => ev w (algebraMap K _ b)) (approach y) (𝓝 (y.val w)) :=
    ((ArtinSoluble.Z.K.Ad.continuous_ev w).tendsto _).comp tendsto_comap
  have ne : y.val w ≠ 0 := (y.isUnit.map (ev w)).ne_zero
  exact (t.eventually_ne ne).mono fun b h e => h (by rw [e, map_zero, map_zero])

theorem tendsto_cut (y : (FiniteAdeles₆ K)ˣ) :
    Tendsto (fun b => cut P (principalIdele₅ (unit b))) (approach y) (𝓝 (cut P y)) := by
  have t (w : FinitePlaceType K) : Tendsto (fun b => (principalIdele₅ (unit b)).val w) (approach y) (𝓝 (y.val w)) :=
    (((ArtinSoluble.Z.K.Ad.continuous_ev w).tendsto _).comp tendsto_comap).congr'
      ((eventually_ne_zero y).mono fun b h => by simp only [principalIdele_apply, unit_val h]; rfl)
  have ne (w : FinitePlaceType K) : y.val w ≠ 0 := (y.isUnit.map (ev w)).ne_zero
  refine Units.isInducing_embedProduct.tendsto_nhds_iff.2 (Tendsto.prodMk_nhds ?_ ?_)
  · exact ((continuous_glue₀ P).tendsto _).comp (tendsto_pi_nhds.2 t)
  · refine (MulOpposite.continuous_op.tendsto _).comp
      (((continuous_glue₀ P).tendsto _).comp (tendsto_pi_nhds.2 fun w => ?_))
    simp only [Units.val_inv_eq_inv_val]
    exact (t w).inv₀ (ne w)

variable (K) (p : ℕ) [Fact p.Prime]

theorem finite_pPl : {w : FinitePlaceType K | (p : 𝓞 K) ∈ w.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 K)}) (by simp [NeZero.ne p])).subset fun _ h =>
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h)

def placesAboveP : Finset (FinitePlaceType K) := (finite_pPl K p).toFinset

variable {K p}

theorem mem_pPl {w : FinitePlaceType K} : w ∈ placesAboveP K p ↔ (p : 𝓞 K) ∈ w.asIdeal := (finite_pPl K p).mem_toFinset

theorem Near.cut_eq {n : ℕ} {y : (FiniteAdeles₆ K)ˣ} (h : Near (p := p) n y) : cut (placesAboveP K p) y = y :=
  cut_self fun w m => (h w).2 (mt mem_pPl.2 m)

theorem Near.mono {m n : ℕ} (le : m ≤ n) {y : (FiniteAdeles₆ K)ˣ} (h : Near (p := p) n y) :
    Near (p := p) m y := fun w => ⟨fun hw => ((h w).1 hw).trans <| by
  rw [map_pow, map_pow]
  refine pow_le_pow_right_of_le_one' ?_ le
  rw [← map_natCast (algebraMap K (w.adicCompletion K)), ArtinSoluble.Z.K.Ad.v_alg]
  simpa using w.valuation_le_one (K := K) (p : 𝓞 K), (h w).2⟩

variable (p) in
theorem eventually_of_nhds (w : FinitePlaceType K) (hw : (p : 𝓞 K) ∈ w.asIdeal) {s : Set (w.adicCompletion K)}
    (hs : s ∈ 𝓝 1) : ∀ᶠ n in (atTop : Filter ℕ), ∀ x : w.adicCompletion K,
      Valued.v (x - 1) ≤ Valued.v ((p : w.adicCompletion K) ^ n) → x ∈ s := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 hs
  filter_upwards [(ArtinSoluble.Z.K.Ad.tendsto_pow hw).norm.eventually_lt_const
    (norm_zero.trans_lt hr)] with n lt x hx
  refine sub (mem_ball_iff_norm.2 ((Valued.toNormedField.norm_le_iff.2 hx).trans_lt ?_))
  simpa using lt

variable (p) in
theorem exists_root {d : ℕ} (hd : d ≠ 0) :
    ∃ n, ∀ y : (FiniteAdeles₆ K)ˣ, Near (p := p) n y → ∃ z : (FiniteAdeles₆ K)ˣ, cut (placesAboveP K p) z ^ d = y := by
  have h (w : FinitePlaceType K) : ∀ᶠ x in 𝓝 (1 : w.adicCompletion K),
      ∃ z : (w.adicCompletion K)ˣ, z.val ^ d = x := by
    let _ : NontriviallyNormedField (w.adicCompletion K) := Valued.toNontriviallyNormedField _ _
    have e := (hasStrictDerivAt_pow d (1 : w.adicCompletion K)).map_nhds_eq (by
      rw [one_pow, mul_one, ← map_natCast (algebraMap K (w.adicCompletion K))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hd))
    rw [one_pow] at e
    rw [← e, eventually_map]
    exact (eventually_ne_nhds one_ne_zero).mono fun z hz => ⟨Units.mk0 z hz, rfl⟩
  obtain ⟨n, hn⟩ := ((placesAboveP K p).eventually_all.2 fun w hw =>
    eventually_of_nhds p w (mem_pPl.1 hw) (h w)).exists
  refine ⟨n, fun y hy => ?_⟩
  choose z hz using fun w (hw : w ∈ placesAboveP K p) => hn w hw _ ((hy w).1 (mem_pPl.1 hw))
  refine ⟨glue (placesAboveP K p) fun w => if hw : w ∈ placesAboveP K p then z w hw else 1, ext fun w => ?_⟩
  rw [pow_apply, cut_apply, glue_apply]
  split_ifs with hw
  · exact hz w hw
  · rw [one_pow, (hy w).2 (mt mem_pPl.2 hw)]

end ArtinAllFieldsLemmas.KatzArtinCriticality
