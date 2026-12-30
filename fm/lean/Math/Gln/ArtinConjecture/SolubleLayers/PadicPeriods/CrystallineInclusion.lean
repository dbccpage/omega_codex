import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning

noncomputable section
namespace ArtinSoluble.P.Cris
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin PeriodModulesAndTowers.PeriodRingRegularity
variable {p : ℕ} [Fact p.Prime]

theorem mem_fil {k : ℕ} {x : BdRPlus p} : x ∈ (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) ^ k ↔ xiBdRPlus p ^ k ∣ x := by
  rw [kerP_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; rfl

theorem isCrisIncl : IsCrisIncl (PeriodModulesAndTowers.PeriodRingRegularity.lam p) :=
  ⟨lam_cc, fun k => ⟨k, fun z => (lam_bdd k z).imp fun _ ⟨d, h⟩ => mem_fil.2 ⟨d, sub_eq_of_eq_add' h⟩⟩⟩

theorem unique {j j' : Acris p →+* BdRPlus p} (h : IsCrisIncl j) (h' : IsCrisIncl j') : j = j' := by
  have th : ∀ x : Ainf p, PadicHodge.θ p x = 0 ↔ xi p ∣ x := fun x => by
    rw [← RingHom.mem_ker, ker_θ, Ideal.mem_span_singleton]
  suffices ∀ k z, xiBdRPlus p ^ k ∣ j z - j' z from RingHom.ext fun z => sub_eq_zero.1 (IsHausdorff.haus
    (inferInstance : IsHausdorff (Ideal.span {xiBdRPlus p}) (BdRPlus p)) _ fun k => by
      simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using this k z)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := h.2 (k + 1)
    obtain ⟨n, hn⟩ := h'.2 (k + 1)
    have : ∀ z, ∃ s d, (p : BdRPlus p) ^ (m + n) * (j z - j' z) = aD p (xi p ^ k * s) + xiBdRPlus p ^ (k + 1) * d := fun z => by
      obtain ⟨r, hr⟩ := hm z
      obtain ⟨r', hr'⟩ := hn z
      obtain ⟨d, (a : _ - aD p r = _)⟩ := mem_fil.1 hr
      obtain ⟨d', (b : _ - aD p r' = _)⟩ := mem_fil.1 hr'
      have e : (p : BdRPlus p) ^ (m + n) * (j z - j' z) =
          aD p (p ^ n * r - p ^ m * r') + xiBdRPlus p ^ (k + 1) * (p ^ n * d - p ^ m * d') := by
        simp only [map_sub, map_mul, map_pow, map_natCast]
        linear_combination p ^ n * a - p ^ m * b
      obtain ⟨s, hs⟩ := xi_pow_dvd_of_dvd_image k _ ((dvd_add_left ((pow_dvd_pow _ k.le_succ).mul_right _)).1 (e ▸ (ih z).mul_left _))
      exact ⟨s, _, hs ▸ e⟩
    choose s d e using this
    intro z
    obtain ⟨c, hc⟩ := (th (s z)).1 (IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {(p : PadicComplexIntegers₃ p)}) (PadicComplexIntegers₃ p)) _ fun N => by
      obtain ⟨y, w, hz⟩ := C_dense z N
      have a : j z - j' z = p ^ N * (j w - j' w) := by
        simp only [hz, map_add, map_mul, map_pow, map_natCast, show j (cc p y) = j' (cc p y) from (h.1 y).trans (h'.1 y).symm]
        ring
      have b := xi_pow_dvd_of_dvd_image (p := p) (k + 1) (xi p ^ k * (s z - p ^ N * s w)) ⟨p ^ N * d w - d z, by
        simp only [map_sub, map_mul, map_pow, map_natCast] at e ⊢
        linear_combination p ^ N * e w - e z + p ^ (m + n) * a⟩
      rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ xi_ne), ← th, map_sub, sub_eq_zero] at b
      simp [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton, b])
    refine ((G.isUnit_p_bdRPlus (p := p)).pow (m + n)).dvd_mul_left.1 ⟨aD p c + d z, ?_⟩
    simp only [e, hc, map_mul, map_pow]; ring

variable (p) in
def incl : Bcris p →ₐ[ℤ_[p]] BdR p := ex_κM.choose.comp (βT ℤ_[p])

theorem incl_injective : Function.Injective (incl p) := ex_κM.choose_spec.1.comp βT_inj

theorem incl_σ (g : Γ p) (x) : incl p (σB g x) = σD g (incl p x) := by
  simp only [incl, AlgHom.comp_apply, βT_σ]; exact ex_κM.choose_spec.2.1 g _

theorem incl_acris_image_eq (z) : incl p (cB z) = dD p (PeriodModulesAndTowers.PeriodRingRegularity.lam p z) := by
  rw [incl, AlgHom.comp_apply, βT_c]; exact ex_κM.choose_spec.2.2 _

theorem mem_bcrisFrobeniusInvariants_iff {x} : x ∈ BcrisFrobeniusInvariants p ↔ ∃ b, φB b = b ∧ incl p b = x := by
  refine ⟨fun ⟨j, J, b, h, k, f, e⟩ => ⟨b, f, Eq.trans ?_ e⟩, fun ⟨b, h⟩ => ⟨_, (incl p).toRingHom, b, isCrisIncl, incl_acris_image_eq, h⟩⟩
  obtain rfl := unique h isCrisIncl
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (incl p).toRingHom) (k := J)
    (RingHom.ext fun z => (incl_acris_image_eq z).trans (k z).symm)) b

end ArtinSoluble.P.Cris
