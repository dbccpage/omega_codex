import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
noncomputable section
namespace ArtinSoluble.LocEuler
open Filter Topology Function PoitouTate₃
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M]

variable (p) in
theorem exists_decomp : ∃ (v : QPlace) (e : PadicHodge.Γ p ≃ₜ* v.D), v.char = p ∧
    ∀ s, PoitouTate₃.ratCyclotomicCharacter p (e s) = cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv := by
  have j : Qb →+* PadicAlgCl p := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p)
  obtain ⟨P, h1, h2, h3⟩ := (PadicHodge.trans p).ind j
  let v : QPlace := ⟨P, h1⟩
  have hD (x : GQ) : x ∈ v.D ↔ ∃ s, PadicHodge.res j s = x := by
    rw [QPlace.D_eq]; exact (SetLike.ext_iff.1 ((PadicHodge.trans p).range _ _ h3) x).symm
  let f : PadicHodge.Γ p →* v.D := MonoidHom.codRestrict (N := GQ) (PadicHodge.res j) v.D fun s => (hD _).2 ⟨s, rfl⟩
  have b : Bijective f := ⟨fun _ _ e => ((PadicHodge.trans p).inj j).1 (congrArg Subtype.val e),
    fun x => ((hD x).1 x.2).imp fun _ e => Subtype.ext e⟩
  have c : Continuous (Equiv.ofBijective f b) := ((PadicHodge.trans p).inj j).2.1.subtype_mk _
  exact ⟨v, .mk' c.homeoOfEquivCompactToT2 f.map_mul, QPlace.char_eq_of_mem hp.out h2, fun s =>
    Units.ext (Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective ((PadicHodge.trans p).eps j s)))⟩

theorem card_eqv_pmul {σ : Type} [Finite M] {k : ℕ} (hk : ∀ m : M, p ^ k • m = 0) (ρ : σ → M →+ M) (u : σ → ℤ_[p]) :
    Nat.card (eqv ρ fun g => pmul (A := ZMod (p ^ k)) (u g)) =
      (AddSubgroup.closure (Set.range fun a : σ × M => ρ a.1 a.2 - pmul (u a.1) a.2)).index := by
  generalize e : AddSubgroup.closure (G := M) _ = N
  have h (f : M →+ ZMod (p ^ k)) : N ≤ f.ker ↔ ∀ g m, f (ρ g m) = pmul (u g) (f m) := by
    simp [← e, Set.range_subset_iff, sub_eq_zero, map_pmul ⟨k, hk⟩ (IsTorsionKilledByPow.zmod k)]
  rw [AddSubgroup.index, ← card_hom_zmod (M := M ⧸ N) (n := p ^ k)
    (QuotientAddGroup.mk_surjective.forall.2 fun m => congrArg QuotientAddGroup.mk (hk m))]
  exact Nat.card_congr ⟨fun f => QuotientAddGroup.lift N f.1 ((h _).2 f.2), fun f => ⟨f.comp (QuotientAddGroup.mk' N),
    (h _).1 fun m hm => by simp [(QuotientAddGroup.eq_zero_iff m).2 hm]⟩, fun _ => rfl, fun _ => by ext; rfl⟩

theorem card_Z_of_equiv {G : Type} [Group G] [TopologicalSpace G] {v : QPlace} (hv : v.char = p) {H : Subgroup v.D}
    (hH : IsOpen (H : Set v.D)) (e : H ≃ₜ* G) {τ : Act G M} (o : τ.Ok p) :
    Nat.card (Z τ) = Nat.card M ^ (H.index + 1) *
      (AddSubgroup.closure (Set.range fun a : G × M => τ a.1 a.2 - pmul (PoitouTate₃.ratCyclotomicCharacter p (e.symm a.1) : ℤ_[p]) a.2)).index := by
  obtain ⟨inv, I⟩ := ClassicalResults.poitouTate p
  obtain ⟨k, hk⟩ := o.tors
  have := o.finite
  have := finiteIndex hH
  let ρ : Act H M := ⟨fun g => τ (e g), by simp, by simp⟩
  have t := (map_continuous e).tendsto' 1 1 (map_one e)
  have t' := (map_continuous e.symm).tendsto' 1 1 (map_one _)
  have ok : ρ.Ok p := ⟨o.finite, o.tors, t.eventually o.sm⟩
  have e1 : Nat.card (Z τ) = Nat.card (Z ρ) := Nat.card_congr
    ⟨fun c => ⟨fun g => c.1 (e g), by simp [ρ, Z.mul c], t.eventually c.2.2⟩,
      fun c => ⟨fun g => c.1 (e.symm g), fun a b => by simpa [ρ] using Z.mul c (e.symm a) (e.symm b), t'.eventually c.2.2⟩,
      fun _ => by simp, fun _ => by simp⟩
  have e2 : eqv ρ ((gm.res v.D).res H) = eqv τ fun g => gm (e.symm g).1.1 := AddSubgroup.ext fun f =>
    e.symm.surjective.forall.trans (forall_congr' fun g => by simp [ρ])
  have e4 := psi_place (inv := inv ⊤ v) (v := v) (by simpa using I.loc ⊤ isOpen_univ v) (ok.ind hH)
  rw [psi_ind ok.sm hH, card_coind, psi, ← e1, e2, ← card_eqv_tw (IsTorsionKilledByPow.zmod (p := p) k) (by rwa [Nat.card_zmod]), if_pos hv] at e4
  unfold tw at e4
  rw [card_eqv_pmul hk, div_div, div_eq_iff (mod_cast mul_ne_zero Nat.card_pos.ne' AddSubgroup.index_ne_zero_of_finite)] at e4
  rw [← Nat.cast_inj (R := ℚ), e4]; push_cast; ring

theorem card_Z_padic {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) {τ : Act H M} (o : τ.Ok p) :
    Nat.card (Z τ) = Nat.card M ^ (H.index + 1) * (AddSubgroup.closure (Set.range fun a : H × M =>
      τ a.1 a.2 - pmul (cyclotomicCharacter (PadicAlgCl p) p a.1.1.toRingEquiv : ℤ_[p]) a.2)).index := by
  obtain ⟨v, e, hv, he⟩ := exists_decomp p
  let H' := H.comap e.symm.toMonoidHom
  let f : H' ≃ₜ* H := .mk' (e.symm.toHomeomorph.subtype fun _ => .rfl) fun _ _ => Subtype.ext (map_mul e.symm _ _)
  rw [card_Z_of_equiv hv (H := H') (hH.preimage (map_continuous e.symm)) f o,
    show H'.index = H.index from H.index_comap_of_surjective e.symm.surjective]
  simp only [← he]; rfl

open IsLocalRing in
theorem euler_char {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite (ResidueField Λ)]
    (hΛ : (p : Λ) ∈ maximalIdeal Λ) {H : Subgroup (PadicHodge.Γ p)} (hH : IsOpen (H : Set (PadicHodge.Γ p))) (χ : H →* Λ)
    (hχ : ∀ j : ℕ, ∀ᶠ g in 𝓝 1, χ g - 1 ∈ maximalIdeal Λ ^ j) :
    Demushkin.Euler χ (fun g => algebraMap ℤ_[p] Λ (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv)) H.index := by
  intro M _ _ _
  let _ := Module.compHom M (algebraMap ℤ_[p] Λ)
  obtain ⟨j, hj⟩ := Demushkin.exists_pow_le Λ M
  let τ : Act H M := ⟨fun g => smulAddHom Λ M (χ g), by simp, by simp [mul_smul]⟩
  have t : IsTorsionKilledByPow p M := ⟨j, fun m => by
    rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow]; exact Module.mem_annihilator.1 (hj (Ideal.pow_mem_pow hΛ j)) m⟩
  have := card_Z_padic hH (τ := τ) ⟨‹_›, t, (hχ j).mono fun g h m => by
    simpa [τ, sub_smul, sub_eq_zero] using Module.mem_annihilator.1 (hj h) m⟩
  simp only [pmul_eq_smul t] at this
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun h => and_congr_right fun c => ?_)) this
  have h1 : h 1 = 0 := by simpa using c 1 1
  refine ⟨fun l => h1 ▸ l.eventually_eq 1, fun l => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩
  rw [← map_mul_left_nhds_one, eventually_map]
  exact l.mono fun a e => by rw [c, e]; simp

end ArtinSoluble.LocEuler
