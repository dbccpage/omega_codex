import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharPDerivations
open ArtinAllFields.Gal IsLocalRing
open scoped TrivSqZeroExt

section basic
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {s : Set R}

theorem der_zero (d : Der f s) : d.1 0 = 0 := by
  have := d.2.1 0 0; simpa using this

theorem der_one (d : Der f s) : d.1 1 = 0 := by
  have := d.2.2.1 1 1; simpa using this

theorem der_natCast (d : Der f s) (n : ℕ) : d.1 n = 0 := by
  induction n with
  | zero => simpa using der_zero d
  | succ n ih => rw [Nat.cast_succ, d.2.1, ih, der_one, add_zero]

theorem der_pow (d : Der f s) (a : R) (n : ℕ) : d.1 (a ^ n) = n * f a ^ (n - 1) * d.1 a := by
  induction n with
  | zero => simpa using der_one d
  | succ n ih =>
    rw [pow_succ', d.2.2.1, ih, map_pow]
    cases n with
    | zero => simp
    | succ n => push_cast [Nat.add_sub_cancel]; ring

theorem der_sum (d : Der f s) {ι : Type} (u : Finset ι) (x : ι → R) : d.1 (∑ i ∈ u, x i) = ∑ i ∈ u, d.1 (x i) :=
  map_sum (AddMonoidHom.mk' d.1 d.2.1) x u

def dualHom (d : Der f s) : R →+* TrivSqZeroExt k k where
  toFun r := TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (d.1 r)
  map_one' := by ext <;> simp [der_one]
  map_mul' a b := by ext <;> simp [d.2.2.1, mul_comm]
  map_zero' := by ext <;> simp [der_zero]
  map_add' a b := by ext <;> simp [d.2.1]

@[simp] theorem fst_dualHom (d : Der f s) (r : R) : (dualHom d r).fst = f r := by simp [dualHom]
@[simp] theorem snd_dualHom (d : Der f s) (r : R) : (dualHom d r).snd = d.1 r := by simp [dualHom]

theorem snd_mem_der (φ : R →+* TrivSqZeroExt k k) (hf : ∀ r, (φ r).fst = f r) (hs : ∀ a ∈ s, (φ a).snd = 0) :
    (fun r => (φ r).snd) ∈ Der f s := by
  refine ⟨fun a b => by simp, fun a b => ?_, hs⟩
  simp [hf, mul_comm]

theorem der_mono {s' : Set R} (h : s ⊆ s') : Der f s' ≤ Der f s := fun _ hd => ⟨hd.1, hd.2.1, fun a ha => hd.2.2 a (h ha)⟩

end basic

section gen
variable {p : ℕ} [hp : Fact p.Prime] {R k : Type} [CommRing R] [Field k] {f : R →+* k} {s : Set R}

theorem charP_of_mem (h : f (p : R) = 0) : CharP k p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using h)

def Gen (p : ℕ) {n : ℕ} (g : Fin n → R) : Prop := ∀ r, ∃ (a : Fin n → R) (b : R), r = (∑ i, a i ^ p * g i) + p * b

variable {n : ℕ} {g : Fin n → R}

theorem der_expand (h : f (p : R) = 0) (d : Der f s) (a : Fin n → R) (b : R) :
    d.1 ((∑ i, a i ^ p * g i) + p * b) = ∑ i, f (a i ^ p) * d.1 (g i) := by
  have z : (p : k) = 0 := by simpa using h
  rw [d.2.1, der_sum]
  simp [d.2.2.1, der_pow, der_natCast, z]

def evalGen (g : Fin n → R) : Der f s →ₗ[k] (Fin n → k) where
  toFun d i := d.1 (g i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalGen_injective (hg : Gen p g) (h : f (p : R) = 0) : Function.Injective (evalGen (f := f) (s := s) g) := by
  intro d d' e
  refine Subtype.ext (funext fun r => ?_)
  obtain ⟨a, b, rfl⟩ := hg r
  rw [der_expand h, der_expand h]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun e i)

theorem finite_der_of_gen (hg : Gen p g) (h : f (p : R) = 0) : FiniteDimensional k (Der f s) :=
  FiniteDimensional.of_injective _ (evalGen_injective hg h)

theorem finrank_le_union [FiniteDimensional k (Der f s)] (a : Finset R) :
    Module.finrank k (Der f s) ≤ Module.finrank k (Der f (s ∪ a)) + a.card := by
  let E : Der f s →ₗ[k] (a → k) :=
    { toFun := fun d i => d.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := E.finrank_range_add_finrank_ker
  have h1 : Module.finrank k (LinearMap.range E) ≤ a.card :=
    (Submodule.finrank_le _).trans (by simp)
  have : FiniteDimensional k (Der f (s ∪ a)) :=
    Submodule.finiteDimensional_of_le (der_mono Set.subset_union_left)
  let J : LinearMap.ker E →ₗ[k] Der f (s ∪ a) :=
    { toFun := fun d => ⟨d.1.1, d.1.2.1, d.1.2.2.1, fun x hx => hx.elim (d.1.2.2.2 x)
        fun hx => congrFun (LinearMap.mem_ker.1 d.2) ⟨x, hx⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h2 : Module.finrank k (LinearMap.ker E) ≤ Module.finrank k (Der f (s ∪ a)) :=
    LinearMap.finrank_le_finrank_of_injective (f := J)
      fun x y e => Subtype.ext (Subtype.ext (show x.1.1 = y.1.1 from congrArg (fun w : Der f (s ∪ a) => w.1) e))
  omega

end gen

section minors
variable {R k : Type} [CommRing R] [Field k]

def minors {n : ℕ} (N : Set (Fin n → R)) (m : ℕ) : Ideal R :=
  Ideal.span {r | ∃ (c : Fin m → Fin n → R) (σ : Fin m → Fin n), (∀ i, c i ∈ N) ∧
    r = Matrix.det (Matrix.of fun i j => c i (σ j))}

theorem rank_ge_iff (f : R →+* k) {n : ℕ} (N : Set (Fin n → R)) (m : ℕ) :
    m ≤ Module.finrank k (Submodule.span k ((fun c => f ∘ c) '' N)) ↔ ¬ minors N m ≤ RingHom.ker f := by
  constructor
  · intro hm hle
    obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent k ((fun c => f ∘ c) '' N)
    have : Fintype b := hli.setFinite.fintype
    have hc : m ≤ Fintype.card b := by
      rw [← finrank_span_eq_card hli, Subtype.range_coe]; exact hsp ▸ hm
    obtain ⟨e⟩ : Nonempty (Fin m ↪ b) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
    choose c hcN hc' using fun i => hb (e i).2
    have li : LinearIndependent k (Matrix.of fun i j => f (c i j)).row := by
      have := hli.comp e e.injective
      rw [show (Matrix.of fun i j => f (c i j)).row = Subtype.val ∘ e from funext hc']
      exact this
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin m → Fin n, LinearIndependent k fun j => (Matrix.of fun i j => f (c i j)).col (σ j) := by
      set A := Matrix.of fun i j => f (c i j)
      have hr : Module.finrank k (Submodule.span k (Set.range A.col)) = m := by
        rw [← Matrix.rank_eq_finrank_span_cols]
        exact li.rank_matrix.trans (Fintype.card_fin m)
      obtain ⟨t, ht, htsp, htli⟩ := exists_linearIndependent k (Set.range A.col)
      have : Fintype t := htli.setFinite.fintype
      have htc : Fintype.card t = m := by
        rw [← finrank_span_eq_card htli, Subtype.range_coe, htsp, hr]
      choose σ hσ using fun j : Fin m => ht ((Fintype.equivFinOfCardEq htc).symm j).2
      refine ⟨σ, ?_⟩
      have := htli.comp _ (Fintype.equivFinOfCardEq htc).symm.injective
      rw [show (fun j => A.col (σ j)) = Subtype.val ∘ (Fintype.equivFinOfCardEq htc).symm from funext hσ]
      exact this
    have hu := (Matrix.linearIndependent_cols_iff_isUnit (A := Matrix.of fun i j => f (c i (σ j)))).1 hσ
    refine ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero ?_
    have := hle (Ideal.subset_span ⟨c, σ, hcN, rfl⟩)
    rw [RingHom.mem_ker, RingHom.map_det] at this
    exact this
  · intro hle
    by_contra hm
    refine hle (Ideal.span_le.2 ?_)
    rintro _ ⟨c, σ, hcN, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.map_det]
    by_contra hd
    have hu : IsUnit (f.mapMatrix (Matrix.of fun i j => c i (σ j))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have li := Matrix.linearIndependent_rows_iff_isUnit.2 hu
    have li2 : LinearIndependent k fun i => f ∘ c i :=
      LinearIndependent.of_comp (LinearMap.funLeft k k σ) li
    have := finrank_span_eq_card li2
    rw [Fintype.card_fin] at this
    refine hm (this.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_)))
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, hcN i, rfl⟩

end minors

section open_
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

theorem openOn_of_gen {n : ℕ} {g : Fin n → R} (hg : Gen p g) (s : Set R) (r : ℕ) :
    OpenOn (Ideal.span {(p : R)}) fun z => z.tangentDim s ≤ r := by
  classical
  let W : Submodule R (Ω[R⁄ℤ]) :=
    Submodule.span R (Set.range (fun x : Ω[R⁄ℤ] => (p : R) • x) ∪ KaehlerDifferential.D ℤ R '' s)
  let π : (Fin n → R) →ₗ[R] (Ω[R⁄ℤ]) ⧸ W :=
    Fintype.linearCombination R fun i => W.mkQ (KaehlerDifferential.D ℤ R (g i))
  refine ⟨minors (LinearMap.ker π : Set (Fin n → R)) (n - r), fun z hz => ?_⟩
  have hp0 : z.f (p : R) = 0 := hz (Ideal.mem_span_singleton_self _)
  have pz : (p : z.k) = 0 := by simpa using hp0
  let V : Submodule z.k (Fin n → z.k) :=
    Submodule.span z.k ((fun c => z.f ∘ c) '' (LinearMap.ker π : Set (Fin n → R)))
  have hrange : LinearMap.range (evalGen (f := z.f) (s := s) g) =
      (V.dualAnnihilator).comap (Module.piEquiv (Fin n) z.k z.k).toLinearMap := by
    ext v
    have hv : v ∈ (V.dualAnnihilator).comap (Module.piEquiv (Fin n) z.k z.k).toLinearMap ↔
        ∀ c ∈ LinearMap.ker π, ∑ i, z.f (c i) * v i = 0 := by
      rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
      constructor
      · intro h c hc
        simpa [Module.piEquiv_apply_apply, smul_eq_mul] using h _ (Submodule.subset_span ⟨c, hc, rfl⟩)
      · intro h w hw
        induction hw using Submodule.span_induction with
        | mem w hw => obtain ⟨c, hc, rfl⟩ := hw; simpa [Module.piEquiv_apply_apply, smul_eq_mul] using h c hc
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul a x _ hx => rw [map_smul, hx, smul_zero]
    rw [hv]
    constructor
    · rintro ⟨d, rfl⟩ c hc
      let D' : Derivation ℤ R z.k := Derivation.mk'
        { toFun := d.1
          map_add' := d.2.1
          map_smul' := fun m x => (AddMonoidHom.mk' d.1 d.2.1).map_zsmul m x }
        fun a b => d.2.2.1 a b
      have hW : W ≤ LinearMap.ker D'.liftKaehlerDifferential := Submodule.span_le.2 (by
        rintro _ (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, Algebra.smul_def]
          exact mul_eq_zero_of_left hp0 _
        · rw [SetLike.mem_coe, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
          exact d.2.2.2 a ha)
      have := congrArg (W.liftQ _ hW) (LinearMap.mem_ker.1 hc)
      simp only [π, Fintype.linearCombination_apply, map_sum, map_smul, map_zero, Submodule.mkQ_apply,
        Submodule.liftQ_apply, Derivation.liftKaehlerDifferential_comp_D] at this
      exact this
    · intro h
      have hsurj : Function.Surjective π := by
        have hgen : ∀ x, W.mkQ (KaehlerDifferential.D ℤ R x) ∈ LinearMap.range π := by
          intro x
          obtain ⟨a, b, rfl⟩ := hg x
          have hWp : ∀ x : Ω[R⁄ℤ], W.mkQ ((p : R) • x) = 0 := fun x =>
            (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span (.inl ⟨x, rfl⟩))
          refine ⟨fun i => a i ^ p, ?_⟩
          have key : ∀ i, W.mkQ (KaehlerDifferential.D ℤ R (a i ^ p * g i)) =
              a i ^ p • W.mkQ (KaehlerDifferential.D ℤ R (g i)) := fun i => by
            rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, smul_comm (g i) (p : R),
              map_add, hWp, add_zero, map_smul]
          rw [map_add, map_add, map_sum, map_sum, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, hWp,
            add_zero, Fintype.linearCombination_apply]
          exact Finset.sum_congr rfl fun i _ => (key i).symm
        rw [← LinearMap.range_eq_top, ← top_le_iff, ← Submodule.map_top (f := W.mkQ) |>.trans W.range_mkQ,
          ← KaehlerDifferential.span_range_derivation, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact hgen x
      have hker : LinearMap.ker π ≤ LinearMap.ker (Fintype.linearCombination R v) := fun c hc => by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        exact h c hc
      let e := π.quotKerEquivOfSurjective hsurj
      let φ : (Ω[R⁄ℤ]) →ₗ[R] z.k :=
        ((LinearMap.ker π).liftQ _ hker).comp (e.symm.toLinearMap.comp W.mkQ)
      let d : R → z.k := fun x => φ (KaehlerDifferential.D ℤ R x)
      refine ⟨⟨d, fun a b => by simp [d], fun a b => ?_, fun a ha => ?_⟩, funext fun i => ?_⟩
      · simp only [d, Derivation.leibniz, map_add, map_smul]; rfl
      · have : W.mkQ (KaehlerDifferential.D ℤ R a) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span (.inr ⟨a, ha, rfl⟩))
        simp only [d, φ, LinearMap.comp_apply, this, map_zero]
      · have : W.mkQ (KaehlerDifferential.D ℤ R (g i)) = e (Submodule.Quotient.mk (Pi.single i 1)) := by
          rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
          simp [π, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
        show φ _ = v i
        simp only [φ, LinearMap.comp_apply, this, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
        simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  have h1 : z.tangentDim s = Module.finrank z.k V.dualAnnihilator := by
    rw [Point.tangentDim, ← LinearMap.finrank_range_of_inj (evalGen_injective (s := s) hg hp0), hrange]
    exact ((Module.piEquiv (Fin n) z.k z.k).ofSubmodule' _).finrank_eq
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  have h3 : n - r ≤ Module.finrank z.k V ↔ _ := rank_ge_iff z.f (LinearMap.ker π : Set (Fin n → R)) (n - r)
  change z.tangentDim s ≤ r ↔ ¬ _ ≤ RingHom.ker z.f
  rw [← h3]
  omega

end open_

end ArtinAllFieldsProofs.CharPDerivations
