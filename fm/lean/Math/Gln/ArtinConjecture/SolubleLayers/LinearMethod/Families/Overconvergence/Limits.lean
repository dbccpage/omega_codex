import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LaurentCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {C : Coef p}
  {Θs : ℕ → E.𝔸 C.Br} {Θ : E.𝔸 C.WW}

namespace OverconvergentLimits
open Iwasawa Topology

section
variable {R R' F : Type} [CommRing R] [CommRing R'] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'} [NontriviallyNormedField F]

theorem exists_exps (c m : ℕ) (x : ℕ → Bdry I T) :
    ∃ b : ℕ → ℕ → R, (∀ j k, b j k ∈ I ^ k) ∧ ∀ j, (x j).Over c m → Bdry.HasExp c m (x j) (b j) := by
  have : ∀ j, ∃ b : ℕ → R, (∀ k, b k ∈ I ^ k) ∧ ((x j).Over c m → Bdry.HasExp c m (x j) b) := fun j => by
    obtain ⟨b, h⟩ | h := em ((x j).Over c m)
    exacts [⟨b, h.mem, fun _ => h⟩, ⟨0, by simp, h.elim⟩]
  choose b h1 h2 using this
  exact ⟨b, h1, h2⟩

theorem map_eq_zero (f : R →+ R') {s : Set R} {x} (hx : x ∈ Ideal.span s) (h : ∀ a ∈ s, ∀ y, f (a * y) = 0) : f x = 0 := by
  obtain ⟨n, y, a, rfl⟩ := Submodule.mem_span_set'.1 hx
  simp [mul_comm (y _), h _ (a _).2]

theorem mem_map_ker [IsNoetherianRing R] [IsNoetherianRing R'] [Bdry.Regular I' T'] {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'}
    (h : Bdry.Extends F f) (hf : Function.Surjective f) (hT : f T = T') (le : I' ≤ I.map f) {x} (hx : F x = 0) :
    x ∈ (RingHom.ker f).map (algebraMap R (Bdry I T)) := by
  set K := (RingHom.ker f).map (algebraMap R (Bdry I T))
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := Bdry I T ⧸ K) _ (IsAdicComplete.le_jacobson_bot (Bdry.ideal I T))).le
    ((Submodule.mem_iInf _).2 fun k => ?_)
  obtain ⟨a, m, h1⟩ := Bdry.approx x k
  have h2 := h.mem_pow h1
  rw [map_sub, hx, zero_sub, neg_mem_iff, h.term hT, Bdry.term_mem_iff] at h2
  obtain ⟨b, h3, e⟩ := (Ideal.mem_map_iff_of_surjective f hf).1 ((Ideal.map_pow f I k).ge (Ideal.pow_right_mono le k h2))
  have h4 := Ideal.add_mem _ h1 (Ideal.mul_mem_right (Bdry.inv I T ^ m) _
    ((Ideal.map_pow (algebraMap R (Bdry I T)) I k).le (Ideal.mem_map_of_mem _ h3)))
  convert Submodule.smul_mem_smul h4 (Submodule.mem_top (x := Submodule.Quotient.mk (p := K) 1)) using 1
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact K.mem_of_dvd ⟨Bdry.inv I T ^ m, by rw [map_sub, smul_eq_mul]; ring⟩
    (Ideal.mem_map_of_mem (algebraMap R (Bdry I T)) ((RingHom.sub_mem_ker_iff f).2 e.symm))

theorem hasLim_smul {a : ℕ → F} {z} (c : F) (h : HasLim a z) : HasLim (fun j => c • a j) (c • z) := by
  rw [Algebra.smul_def]; exact (HasLim.const c).mul h

theorem hasLim_val [CompleteSpace F] [Bdry.Regular I T] [Bdry.Regular I' T'] {c m : ℕ} {t : F} {e : R → F} {e' : R' → Ultra F}
    (h : Bdry.Conv I T c e t) (h' : Bdry.Conv I' T' c e' t) {x : ℕ → Bdry I T} {y : Bdry I' T'} {a : ℕ → ℕ → R} {b}
    (ha : ∀ᶠ j in hyperfilter ℕ, Bdry.HasExp c m (x j) (a j)) (hb : Bdry.HasExp c m y b)
    (l : ∀ k, HasLim (fun j => e (a j k)) (e' (b k))) : HasLim (fun j => Bdry.val e t (x j)) (Bdry.val e' t y) := .of_approx fun ε hε => by
  obtain ⟨M, q, q0, q1, hM⟩ := h.norm_term
  obtain ⟨K, h1, h2⟩ := ((Metric.tendsto_nhds.1 (h'.hasSum hb).tendsto_sum_nat ε hε).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul (M * (‖t‖ ^ m)⁻¹)).div_const (1 - q) |>.eventually_le_const
      (u := ε) (by simpa))).exists
  rw [dist_eq_norm'] at h1
  refine ⟨_, _, .sum (.range K) fun k _ => hasLim_smul (t ^ (c * k + m))⁻¹ (l k), h1.le, ha.mono fun j ha => ?_⟩
  rw [norm_sub_rev]
  exact (norm_sub_le_of_geometric_bound_of_hasSum q1 (fun k => hM m k _ (ha.mem k)) (h.hasSum ha) K).trans h2

variable [IsLocalRing R] [IsLocalRing R']

theorem hasLim_ev {ι : R →+* ℂ_[p]} {ι' : R' →+* Ultra ℂ_[p]} (h : IsPoint ι) (h' : IsPoint ι') {a : ℕ → Iwasawa R G} {b : Iwasawa R' G}
    (l : ∀ U g, HasLim (fun j => ι ((proj U (a j)).coeff g)) (ι' ((proj U b).coeff g))) (χ : Chars G ℂ_[p]) :
    HasLim (fun j => ev ι (a j) χ) (ev ι' b χ) := .of_approx fun ε hε => by
  obtain ⟨M, h1, h2⟩ : ∃ M, (∀ a, ‖ι a‖ ≤ M) ∧ ∀ a, ‖ι' a‖ ≤ M :=
    let ⟨M, _, _, _, h⟩ := h; let ⟨M', _, _, _, h'⟩ := h'
    ⟨M ⊔ M', fun a => le_sup_of_le_left (by simpa using h 0 a), fun a => le_sup_of_le_right (by simpa using h' 0 a)⟩
  obtain ⟨ρ, ρ0, hρ⟩ := exists_pos_mul_lt hε M
  have hc : Continuous fun g => (χ g : ℂ_[p]) := Units.continuous_val.comp χ.continuous
  obtain ⟨U, hU⟩ := Integ.exists_oscillationLe (p := p) hc ρ0
  simp only [← dist_eq_norm, ev_eq_integ]
  refine ⟨_, _, ?_, (Integ.dist_integral_riemannSum_le (p := p) h2 hc b hU).trans hρ.le, .of_forall fun j => (Integ.dist_integral_riemannSum_le (p := p) h1 hc (a j) hU).trans hρ.le⟩
  simp only [Integ.riemannSum₃, Integ.S_mapDomain]
  change HasLim (fun j => (proj U (a j)).coeff.sum fun g a => (χ g.out : ℂ_[p]) • ι a)
    ((proj U b).coeff.sum fun g a => (χ g.out : ℂ_[p]) • ι' a)
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  simp only [Finsupp.sum_fintype, map_zero, smul_zero, implies_true]
  exact .sum _ fun g _ => hasLim_smul _ (l U g)

variable (E) [IsNoetherianRing R] [PComplete p R]

theorem exists_mem_pow (l : (ℕ → R) →+* R') [IsLocalHom (l.comp (Pi.constRingHom ℕ R))] {k : ℕ} {a : ℕ → Iwasawa R G}
    (h : ∀ j, a j ∈ E.I R ^ k) : ∃ b ∈ E.I R' ^ k, ∀ U g, (proj U b).coeff g = l fun j => (proj U (a j)).coeff g := by
  have : ∀ a : ℕ → Iwasawa R G, ∃ b, ∀ j, mapCoeff G (Pi.evalRingHom (fun _ : ℕ => R) j) b = a j := fun a =>
    ⟨(Kernel.piEquiv (ℕ → R) G).symm fun i j => Kernel.piEquiv R G (a j) i, fun j => (Kernel.piEquiv R G).injective (funext fun i => by
      rw [Kernel.piEquiv_mapCoeff, LinearEquiv.apply_symm_apply]; rfl)⟩
  choose up hup using this
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (E.I R ^ k))
  choose r hr using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (h j))
  refine ⟨mapCoeff G l (∑ i, up (r · i) * mapCoeff G (Pi.constRingHom ℕ R) (s i)), ?_, fun U g => ?_⟩
  · simp only [map_sum, map_mul, mapCoeff_mapCoeff]
    refine sum_mem fun i _ => Ideal.mul_mem_left _ _ ?_
    simpa using Ideal.le_comap_pow _ k (Ideal.pow_right_mono (E.isHom_id.I_le (l.comp (Pi.constRingHom ℕ R))) k
      (hs.le (Submodule.subset_span ⟨i, rfl⟩)))
  · rw [coeff_proj_mapCoeff]
    refine congrArg l (funext fun j => (coeff_proj_mapCoeff (Pi.evalRingHom (fun _ : ℕ => R) j) _ U g).symm.trans ?_)
    refine congrArg (fun x => (proj U x).coeff g) ?_
    simp only [← hr, map_sum, map_mul, hup, mapCoeff_mapCoeff]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (mapCoeff_id _)

theorem exists_edge (N : Subgroup G) (hN : ∀ g ∈ N, E.ℓ g = 1) (δ : Chars G F) (hδ : ∀ g ∈ N, δ g = 1) :
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (φ : G →ₜ* H) (E' : Edge p H) (δ' : Chars H F),
      Function.Surjective φ ∧ {g | φ g = 1} = N.topologicalClosure ∧ (∀ g, E'.ℓ (φ g) = E.ℓ g) ∧ (E'.D : Set H) = φ '' E.D ∧
        φ E.γ = E'.γ ∧ δ'.comp φ = δ := by
  have := N.isClosed_topologicalClosure
  let φ : G →ₜ* G ⧸ N.topologicalClosure := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  have down : ∀ {A : Type} [Group A] [TopologicalSpace A] [T2Space A] (f : G →ₜ* A), (∀ g ∈ N, f g = 1) →
      ∃ f' : G ⧸ N.topologicalClosure →ₜ* A, ∀ g, f' (φ g) = f g := fun f h =>
    ⟨⟨QuotientGroup.lift _ f.toMonoidHom (N.topologicalClosure_minimal h (isClosed_singleton.preimage f.continuous)),
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous⟩, fun _ => rfl⟩
  have : T2Space (Multiplicative ℚ_[p]) := inferInstanceAs (T2Space ℚ_[p])
  obtain ⟨ℓ, hℓ⟩ := down E.ℓ hN
  obtain ⟨δ', e⟩ := down δ hδ
  have zp := IsFiniteZpModule.of_surjective (p := p) φ Quot.mk_surjective
  have := E.zpFinite
  refine ⟨_, _, _, zp, φ, ⟨ℓ, E.D.map φ.toMonoidHom, .subgroup _ (((isCompact_iff_compactSpace (s := (E.D : Set G))).2
    (inferInstanceAs (CompactSpace E.D))).image φ.continuous).isClosed, φ E.γ, ⟨_, E.γ_mem, rfl⟩, (hℓ _).trans_ne E.ℓ_γ, ?_⟩, δ',
    Quot.mk_surjective, Set.ext QuotientGroup.eq_one_iff, hℓ, rfl, rfl, ContinuousMonoidHom.ext e⟩
  rintro _ ⟨d, h, rfl : φ d = _⟩
  simpa only [hℓ] using E.norm_le d h

theorem mem_of_val [IsAdicComplete (maximalIdeal R) R] {ι : R →+* ℂ_[p]} (hι : IsPoint ι) (inj : Function.Injective ι) {N : Subgroup G}
    (hN : ∀ g ∈ N, E.ℓ g = 1) {x : E.𝔸 R} (hx : x.IsOver) (z : Roots p ℂ_[p]) {δ : Chars G ℂ_[p]} (hδ : ∀ g ∈ N, δ g = 1)
    (h : ∀ ξ : Chars G ℂ_[p], IsOfFinOrder ξ → (∀ g ∈ N, ξ g = 1) → ∃ᶠ n in atTop, E.val ι x (E.θ z n * (δ * ξ)) = 0) :
    x ∈ Ideal.span ((fun g => (E.univ R g).1 - 1) '' N) := by
  obtain ⟨H, _, _, _, φ, E', δ, sur, ker, hℓ, hD, hγ, rfl⟩ := exists_edge E N hN δ hδ
  have hom : E.IsHom E' φ := ⟨fun d h => hD.ge ⟨d, h, rfl⟩, fun _ _ => by rw [hℓ]⟩
  let pb : Chars H ℂ_[p] →* Chars G ℂ_[p] := .mk' (·.comp φ) fun _ _ => rfl
  have h0 := E'.eq_zero hι z inj (Edge.isOver_map (.id R) hom hx) δ fun ξ hξ => by
    refine (h _ (pb.isOfFinOrder hξ) fun g k => (congrArg ξ (ker.ge (N.le_topologicalClosure k))).trans (map_one ξ)).mp ?_
    filter_upwards [(E'.tendsto_θ_mul z (δ * ξ)).eventually (E.val_map hι hom (.id R) hx)] with n h1 h2
    rw [h1, ← h2, ← Edge.θ_comp hℓ]; rfl
  have := mem_map_ker (f := (push R φ).toRingHom) ⟨fun a => by simp, fun a h => by simpa using hom.I_le (.id R) h⟩ (push_surjective sur)
    (by simp [Edge.T, hγ]) (E'.I_le (fun a h => by simpa using Ideal.mem_map_of_mem (push R φ).toRingHom (E.algebraMap_mem_I h))
      fun d h e => by
        obtain ⟨d, k, rfl⟩ := hD.le h
        simpa using Ideal.mem_map_of_mem (push R φ).toRingHom (E.of_sub_one_mem_I R k (hℓ d ▸ e))) h0
  rw [show RingHom.ker (push R φ).toRingHom = _ from ker_push φ, ker, ← N.closure_eq, augIdeal_topologicalClosure, augIdeal, Ideal.map_span,
    Set.image_image] at this
  simpa using this
end

variable (C) in
theorem exists_lim : ∃ l : (ℕ → C.Br) →+* C.WW, IsLocalHom (l.comp (Pi.constRingHom ℕ _)) ∧ ∀ a, HasLim (fun j => (a j).1) (l a).1 := by
  have : ∀ a : ℕ → C.Br, ∃ z : C.WW, HasLim (fun j => (a j).1) z.1 := fun a =>
    let ⟨z, h⟩ := exists_hasLim (.of_forall fun j => C.unramifiedCompositumRing_dvd_iff.1 (one_dvd (a j))); ⟨⟨z, C.mem_ultralimitRing.2 ⟨_, fun j => (a j).2, h⟩⟩, h⟩
  choose l h using this
  refine ⟨.mk' ⟨⟨l, Subtype.ext ((h 1).unique .one)⟩, fun a b => Subtype.ext ((h (a * b)).unique ((h a).mul (h b)))⟩
    fun a b => Subtype.ext ((h (a + b)).unique ((h a).add (h b))), ⟨fun a (k : IsUnit (l fun _ => a)) => ?_⟩, h⟩
  rw [isUnit_iff_dvd_one] at k ⊢
  simpa [C.unramifiedCompositumRing_dvd_iff, C.ultralimitRing_dvd_iff, (h fun _ => a).unique (.const a.1)] using k

end OverconvergentLimits

theorem exists_isLimit {c m : ℕ} (h : ∀ᶠ j in hyperfilter ℕ, (Θs j).Over c m) : ∃ Θ, IsLimit E Θs Θ := by
  obtain ⟨l, _, hl⟩ := OverconvergentLimits.exists_lim C
  obtain ⟨bs, h1, h2⟩ := OverconvergentLimits.exists_exps c m Θs
  choose b hb e using fun k => OverconvergentLimits.exists_mem_pow E l (h1 · k)
  obtain ⟨Θ, hΘ⟩ := Bdry.exists_hasExp (T := E.T C.WW) c m hb
  exact ⟨Θ, c, m, bs, b, hΘ, h.mono h2, fun k U g => by rw [e]; exact hl _⟩

theorem IsLimit.isOver (h : IsLimit E Θs Θ) : Θ.IsOver := let ⟨c, m, _, b, h, _⟩ := h; ⟨c, m, b, h⟩

theorem IsLimit.hasLim (h : IsLimit E Θs Θ) :
    ∀ᶠ χ in E.near ℂ_[p], HasLim (fun j => E.val C.Br.subtype (Θs j) χ) (E.val C.WW.subtype Θ χ) := by
  obtain ⟨c, m, bs, b, h1, h2, h3⟩ := h
  filter_upwards [E.eventually_conv (C := ℂ_[p]) C.isPoint_unramifiedCompositumRing c, E.eventually_conv (C := ℂ_[p]) C.isPoint_ultralimitRing c] with χ k1 k2
  exact OverconvergentLimits.hasLim_val k1 k2 h2 h1 fun k => OverconvergentLimits.hasLim_ev C.isPoint_unramifiedCompositumRing C.isPoint_ultralimitRing (h3 k) χ

theorem Coord.eq_zero (κ : Coord E) {N : Subgroup G} (hN : ∀ g ∈ N, g ∈ κ.U ∧ E.ℓ g = 1) {F : E.𝔸 C.Br} (hF : F.IsOver)
    (z : Roots p ℂ_[p]) {δ : Chars G ℂ_[p]} (hδ : ∀ g ∈ N, δ g = 1)
    (h : ∀ ξ : Chars G ℂ_[p], IsOfFinOrder ξ → (∀ g ∈ N, ξ g = 1) → ∃ᶠ n in atTop, E.val C.Br.subtype F (E.θ z n * (δ * ξ)) = 0) :
    κ.fn C F = 0 := by
  have := OverconvergentLimits.mem_of_val E C.isPoint_unramifiedCompositumRing Subtype.val_injective (fun g h => (hN g h).2) hF z hδ h
  refine OverconvergentLimits.map_eq_zero (κ.fn C).toAddMonoidHom this ?_
  rintro _ ⟨g, hg, rfl⟩ y
  rw [sub_one_mul, map_sub, sub_eq_zero]
  exact κ.inv C y g (hN g hg).1 (hN g hg).2

end ArtinSoluble.L.Fam
