import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.Functoriality.SmallRank.Assembly.EndTheorems.ImplicationsPart03
noncomputable section
namespace ArtinSoluble.P.RecWt
open Filter Topology ClassFieldsTheory.LA Log PadicPeriodWeights
open PadicHodge hiding io
open WeilDeligneTheory (weilReciprocityMap LocalInertiaGroup)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {l φ : Γ p → Qp p} {g : Γ p}

theorem hom_pow (h : IsHom H l) (hg : g ∈ H) (n : ℕ) : l (g ^ n) = n * l g := by
  rw [← nsmul_eq_mul]; exact map_pow (MonoidHom.mk' (fun g : H => Multiplicative.ofAdd (l g)) fun a b => h.1 a a.2 b b.2) ⟨g, hg⟩ n
theorem exists_pow {Q : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, Q g) : ∃ n : ℕ, n ≠ 0 ∧ ∀ g, Q (g ^ n) := by
  obtain ⟨U, o, k⟩ := ex_open h
  have := U.quotient_finite_of_isOpen o
  have := U.finiteIndex_of_finite_quotient
  exact ⟨U.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, fun g => k _ (U.normalCore_le (Subgroup.pow_index_mem _ g))⟩
theorem isHom_padicLogarithm_of_character (h : Ch H φ) (o : IsOpen (H : Set (Γ p))) : (∀ g ∈ H, ‖φ g‖ = 1) ∧ IsHom H fun g => padicLogarithm (φ g) := by
  choose! μ e using fun g (m : g ∈ H) => (h.ne m).isUnit
  have n : ∀ g ∈ H, ‖φ g‖ = 1 := fun g m => e g m ▸ PadicPeriodWeights.norm_eq (μ := μ)
    ⟨fun a x b y => Units.ext (by simp [e, x, y, mul_mem, h.mul]), h.cont.congr e⟩ o m
  exact ⟨n, fun a x b y => by simp only [h.mul a x b y, padicLogarithm_mul₂ (n a x) (n b y)], fun g m => (continuousAt_padicLogarithm (n g m)).comp_continuousWithinAt (h.cont g m)⟩
theorem ev_nr (h : Ch H φ) (o : IsOpen (H : Set (Γ p))) : ∀ᶠ g in 𝓝 1, Nr (toPadicComplex₂ (φ g)) :=
  (tend_nr (h.tend o) (r := ‖(p : ℂ_[p])‖) (by simp [hp.out.ne_zero])).mono fun _ h => (norm_padicComplexEmbedding_sub_one _).trans_lt h
theorem of_per (h : Ch H φ) (o : IsOpen (H : Set (Γ p))) (k : Per φ) : HasWt (fun g => padicLogarithm (φ g)) 1 0 :=
  hasWt_iff.2 (k.cob.congr ((ev_nr h o).mono fun g n => (toCp_padicLog_eq_lg n).symm.trans (by simp)))

theorem exists_eq_mul_padicLogarithm_character (h : IsHom H l) (o : IsOpen (H : Set (Γ p))) : ∃ c φ, Ch H φ ∧ ∀ g ∈ H, l g = c * padicLogarithm (φ g) := by
  obtain ⟨U, le, o, φ, c, k⟩ := exists_exp h o
  obtain ⟨n, n0, m⟩ := exists_pow (ev_open o)
  have inj : ∀ a ∈ U, ∀ b ∈ U, l b = l a → φ b = φ a := fun a x => (mul_left_surjective a).forall.2 fun b y e => by
    replace y := (U.mul_mem_cancel_left x).1 y
    rw [h.1 a (le x) b (le y), add_eq_left, ← (k b y).2] at e
    rw [c.mul a x b y, eq_one_of_padicLog_eq_zero (by rw [← norm_padicComplexEmbedding_sub_one, ← norm_padicComplexEmbedding, map_natCast]; exact (k b y).1) e, mul_one]
  refine ⟨(n : Qp p)⁻¹, fun g => φ (g ^ n), ⟨by simpa using c.one, fun a x b y => ?_, (c.cont.comp_continuous (continuous_pow n) m).continuousOn⟩,
    fun g x => by simp [(k _ (m g)).2, hom_pow h x, n0]⟩
  rw [← c.mul _ (m a) _ (m b)]
  refine inj _ (mul_mem (m a) (m b)) _ (m _) ?_
  rw [h.1 _ (le (m a)) _ (le (m b)), hom_pow h x, hom_pow h y, hom_pow h (mul_mem x y), h.1 a x b y, mul_add]

variable {x : WeilDeligneTheory.Pt} {j : AlgebraicClosure ℚ →+* Qp p} {e : x.K →+* Qp p}
open Classical in
theorem of_expansion (E : ClassFieldsTheory.T.Emb x j e) (h : IsHom (localGaloisComap j x.k x.P) l) {ι : Type} [Fintype ι] (a : ι → Qp p) (t : ι → Γ p)
    (k : ∀ᶠ g in 𝓝 1, ∀ w : x.W, w.1 = res j g → w.1 ∈ LocalInertiaGroup x.k x.P → l g = ∑ i, a i * padicLogarithm (t i (e (weilReciprocityMap x w)))) :
    (∀ g (w : x.W), w.1 = res j g → w.1 ∈ LocalInertiaGroup x.k x.P → l g = ∑ i, a i * padicLogarithm (t i (e (weilReciprocityMap x w)))) ∧
    ∀ s, wtHom l s = ∑ i, if s⁻¹ * t i ∈ localGaloisComap j x.k x.P then a i else 0 := by
  have o := opH E
  obtain ⟨ψ, -, c, rc, -⟩ := ex_psi ClassFieldsTheory.classFieldTheory_of_reciprocity E
  specialize c e E.2.1
  have n1 := (isHom_padicLogarithm_of_character c o).1
  have hi := fun i => (isHom_padicLogarithm_of_character (c.gal (t i)) o).2
  have d : IsHom (localGaloisComap j x.k x.P) fun g => l g - ∑ i, a i * padicLogarithm (t i (e (ψ g))) := ⟨fun u x v y => by
    have := fun i => (hi i).1 u x v y
    simp only [h.1 u x v y, this, mul_add, Finset.sum_add_distrib]; ring, h.2.sub (continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (hi i).2)⟩
  obtain ⟨n, n0, k⟩ := exists_pow k
  have z : ∀ g (w : x.W), w.1 = res j g → w.1 ∈ LocalInertiaGroup x.k x.P → l g - ∑ i, a i * padicLogarithm (t i (e (ψ g))) = 0 := fun g w u v => by
    have := (hom_pow d ((LarsenPink.mem_localGaloisSubgroup_iff E.1).2 (u ▸ v.2)) n).symm
    have u' : (w ^ n).1 = res j (g ^ n) := by simp [u]
    rw [rc _ _ u' (pow_mem v n), k g _ u' (pow_mem v n), sub_self] at this
    simpa [n0] using this
  refine ⟨fun g w u v => by rw [← rc g w u v]; exact sub_eq_zero.1 (z g w u v), fun s => HasWt.wtHom_eq ?_⟩
  have w1 : ∀ t : Γ p, HasWt (fun g => padicLogarithm (t (e (ψ g)))) 1 (if t ∈ localGaloisComap j x.k x.P then 1 else 0) := fun t => by
    split_ifs with m <;> rw [ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes E] at m
    swap; exact of_per (c.gal t) o (per_tau ClassFieldsTheory.classFieldTheory_of_reciprocity E c rc t m)
    have q := Ch_holds_ep.mul' c.inv
    have := HasWt.eps.sub ((of_per (q.mul' q) o (by simpa only [sq] using per_eps ClassFieldsTheory.classFieldTheory_of_reciprocity E c rc)).const_mul 2⁻¹)
    rw [mul_zero, sub_zero] at this
    refine this.congr ((ev_open o).mono fun g hg => ?_)
    rw [m, ← sq, plog_pow ((isHom_padicLogarithm_of_character q o).1 g hg), ← div_eq_mul_inv, padicLogarithm_div ((isHom_padicLogarithm_of_character Ch_holds_ep o).1 g hg) (n1 g hg)]; simp
  have w2 := fun i => (((w1 (s⁻¹ * t i)).gal s).congr (l' := fun g => padicLogarithm (t i (e (ψ g)))) ((ev_open o).mono fun g hg => by
    rw [padicLogarithm_galois (n1 g hg), padicLogarithm_galois (n1 g hg)]; simp)).const_mul (a i)
  simpa using (d.hasWt_unram o fun g m i => let ⟨w, u, v⟩ := ine E m i; z g w u v).add (HasWt.sum .univ w2)

theorem expansion (E : ClassFieldsTheory.T.Emb x j e) (h : IsHom (localGaloisComap j x.k x.P) l) (w : x.W) (u : w.1 = res j g) (v : w.1 ∈ LocalInertiaGroup x.k x.P) :
    l g = ∑ᶠ s : Γ p ⧸ localGaloisComap j x.k x.P, wtHom l s.out * padicLogarithm (s.out (e (weilReciprocityMap x w))) := by
  have o := opH E
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (Γ p ⧸ localGaloisComap j x.k x.P)
  obtain ⟨b, φ, c, eq⟩ := exists_eq_mul_padicLogarithm_character h o
  obtain ⟨μ, m1, m2⟩ := ex_mu ClassFieldsTheory.classFieldTheory_of_reciprocity E c
  obtain ⟨ψ, -, cψ, rc, -⟩ := ex_psi ClassFieldsTheory.classFieldTheory_of_reciprocity E
  specialize cψ e E.2.1
  obtain ⟨M, _, I, hI⟩ := ex_M E
  have hI' : ∀ a : M, e (I.symm a) = a := fun a => by rw [← hI, I.apply_symm_apply]
  let dn : Mˣ →* x.Kˣ := Units.map I.symm.toRingHom.toMonoidHom
  obtain ⟨a, r, r0, -, lin⟩ := log_lin (μ.comp dn) (fun ε h0 => (m2 ε h0).imp fun r a => ⟨a.1, fun u hu => a.2 _ (by rwa [← hI'] at hu)⟩) fun u hu => by
    obtain ⟨γ, w, a, b, d⟩ := exists_inertia_reciprocity_eq_unit ClassFieldsTheory.classFieldTheory_of_reciprocity E (ClassFieldsTheory.LA.val_one E.2.1 (a := dn u) (by rw [Nr, norm_padicComplexEmbedding_sub_one, ← hI'] at hu; exact hu.trans PadicHodge.norm_p_lt))
    rw [MonoidHom.comp_apply, ← Units.ext d, m1 γ w a]
    exact (c.fix o).mono fun g hg => hg γ ((LarsenPink.mem_localGaloisSubgroup_iff E.1).2 (a ▸ b.2))
  let T : Γ p → M →ₐ[ℚ_[p]] Qp p := fun s => s.toAlgHom.comp M.val
  have Te : ∀ s y, T s (I y) = s (e y) := fun s y => congrArg s (hI y)
  have Ti : ∀ s t, T t = T s ↔ (s : Γ p ⧸ localGaloisComap j x.k x.P) = t := fun s t => by
    rw [QuotientGroup.eq, ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes E, AlgHom.ext_iff, I.surjective.forall]; simp [Te, AlgEquiv.symm_apply_eq]
  have bij : Function.Bijective fun s : Γ p ⧸ localGaloisComap j x.k x.P => T s.out := ⟨fun s t e => by simpa using (Ti _ _).1 e.symm,
    fun τ => let ⟨s, k⟩ := ext_hom τ; ⟨s, ((Ti s _).2 (by simp)).trans (AlgHom.ext k)⟩⟩
  obtain ⟨k1, k2⟩ := of_expansion E h (fun s : Γ p ⧸ localGaloisComap j x.k x.P => b * a (T s.out)) Quotient.out (by
    filter_upwards [ev_open o, tend_nr (cψ.tend o) r0, eventually_all.2 fun s : Γ p ⧸ localGaloisComap j x.k x.P => ev_nr (cψ.gal s.out) o] with g m near nr w u v
    rw [rc g w u v] at near nr
    obtain ⟨y, y1, y2⟩ : ∃ y : Mˣ, dn y = weilReciprocityMap x w ∧ y.1 = I (weilReciprocityMap x w) :=
      ⟨Units.map I.toRingHom.toMonoidHom (weilReciprocityMap x w), Units.ext (I.symm_apply_apply _), rfl⟩
    have := lin y (by rwa [y2, hI])
    rw [MonoidHom.comp_apply, y1, y2, m1 g w u, ← bij.sum_comp] at this
    simp only [eq g m, mul_assoc, ← Finset.mul_sum, Te] at this ⊢
    refine congrArg _ (toPadicComplex₂.injective ((toCp_padicLog_eq_lg this.1).trans (this.2.trans ?_)))
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul, toCp_padicLog_eq_lg (nr s)]; try rfl)
  rw [k1 g w u v, finsum_eq_sum_of_fintype]
  classical
  simp [k2, ← QuotientGroup.eq]
end ArtinSoluble.P.RecWt
