import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Places
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes)
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
open scoped Classical
namespace ArtinSoluble.X.CyclicBaseChange₂.Tr
variable {F L : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ}

theorem exists_restrict {E : Type} [Field E] (j : L →+* E) (s : E ≃+* E) (h : ∀ a, s (j (algebraMap F L a)) = j (algebraMap F L a)) :
    ∃ σ : L ≃ₐ[F] L, ∀ a, s (j a) = j (σ a) := by
  algebraize [j, j.comp (algebraMap F L)]
  exact ⟨_, fun a => ((AlgEquiv.ofRingEquiv (R := F) (f := s) h).restrictNormal_commutes L a).symm⟩

theorem le_rat {T N} (b : BaseChangeDecomposition σ m n T N) (hn : 0 < n) (u : N) (a : L) : (b.le u).s (algebraMap L _ a) = algebraMap L _ (σ a) := by
  obtain rfl | ha := eq_or_ne a 0
  · simp only [map_zero]
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin n) L, γ.val ⟨0, hn⟩ ⟨0, hn⟩ = a := ⟨GeneralLinearGroup.scalar _ (.mk0 a ha), by simp⟩
  have := congrArg (·.1.2 u) (b.cj (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ γ))
  simp only [b.L_N] at this
  rw [show AutomorphicRepresentationsGL.cjE σ.toRingEquiv (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ γ) = _ from AutomorphicRepresentationsGL.adelicTransport_rational _ γ] at this
  exact congrArg (·.val ⟨0, hn⟩ ⟨0, hn⟩) this.symm

theorem eventually_pow {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K] (m : ℕ) : ∀ᶠ x : K in 𝓝 1, ∃ y, y ^ (m + 1) = x := by
  rw [← one_pow (M := K) (m + 1), ← (hasStrictDerivAt_pow (m + 1) (1 : K)).map_nhds_eq (by simpa using Nat.cast_add_one_ne_zero m)]
  exact range_mem_map

theorem exists_gen (pr : (m + 1).Prime) (fr : Module.finrank F L = m + 1) (hn : 0 < n) {u : Pl F} {w : Pl L} (e : SimpleTraceFormula.LocalCyclicExtension u w (m + 1)) (ex : IsExt e.ι) :
    ¬ SimpleTraceFormula.Splits L u ∧ ∃ σ : L ≃ₐ[F] L, orderOf σ = m + 1 ∧ ∀ g, e.θ n g = cp w (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL w g)).2 := by
  have uniq (s : Fv L w ≃+* Fv L w) (ns : ∀ x, ‖s x‖ = ‖x‖) (h : ∀ a : L, e.s (algebraMap L _ a) = s (algebraMap L _ a)) : e.s = s :=
    DFunLike.coe_injective ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).equalizer
      (AddMonoidHomClass.isometry_of_norm _ e.ns).continuous (AddMonoidHomClass.isometry_of_norm _ ns).continuous (funext h))
  have ne : e.s ≠ 1 := fun h => pr.ne_one (e.ord.symm.trans (orderOf_eq_one_iff.2 h))
  obtain ⟨σ, hσ⟩ := exists_restrict (F := F) (algebraMap L (Fv L w)) e.s fun a => (e.fix _).2 ⟨_, ex.2 a⟩
  have ord : orderOf σ = m + 1 := (pr.eq_one_or_self_of_dvd _ (fr ▸ IsGalois.card_aut_eq_finrank F L ▸ orderOf_dvd_natCard σ)).resolve_left
    fun h => ne (uniq 1 (fun _ => rfl) fun a => by rw [hσ, orderOf_eq_one_iff.1 h]; rfl)
  obtain ⟨-, -, same, -, -, bc⟩ := SimpleTraceFormula.local_field_facts_hold F L σ m n pr fr ord hn
  have ns : ¬ SimpleTraceFormula.Splits L u := fun h => by
    obtain ⟨b⟩ := bc {u} ∅ (by simpa using h) (by simp)
    obtain ⟨k, rfl, -⟩ := b.wT_all ⟨u, Finset.mem_singleton_self u⟩ w e.ι ex
    refine ne (RingEquiv.ext fun x => (e.fix x).2 ?_)
    rw [same _ _ _ _ ex (b.ιT_ext ⟨u, _⟩ k).1]
    exact (b.ιT _ k).surjective x
  obtain ⟨b⟩ := bc ∅ {u} (by simp) (by simpa using ns)
  obtain rfl := b.w_uniq ⟨u, Finset.mem_singleton_self u⟩ w e.ι ex
  refine ⟨ns, σ, ord, fun g => .trans ?_ (SimpleTraceFormula.SpectralComparison.Loct.localGaloisTwist_eq_component b _ g)⟩
  rw [SimpleTraceFormula.LocalCyclicExtension.θ, uniq _ (b.le _).ns fun a => (hσ a).trans (le_rat b hn _ a).symm]

theorem eventually_isNorm {u : Pl F} {w : Pl L} (e : SimpleTraceFormula.LocalCyclicExtension u w (m + 1)) : ∀ᶠ g : GLv (Fin n) u in 𝓝 1, IsNorm e g.val.det := by
  have : CharZero (Fv F u) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have c : Tendsto (fun g : GLv (Fin n) u => g.val.det) (𝓝 1) (𝓝 1) := Units.continuous_val.matrix_det.tendsto' _ _ (by simp)
  refine (c.eventually (eventually_pow (K := Fv F u) m)).mono fun g ⟨y, h⟩ => ⟨e.ι y, ?_⟩
  have fix (i : ℕ) : (e.s ^ i) (e.ι y) = e.ι y := (MulAction.stabilizer (Fv L w ≃+* Fv L w) (e.ι y)).pow_mem ((e.fix _).2 ⟨y, rfl⟩) i
  simp only [fix, Finset.prod_const, Finset.card_range, ← h, map_pow]

end ArtinSoluble.X.CyclicBaseChange₂.Tr
