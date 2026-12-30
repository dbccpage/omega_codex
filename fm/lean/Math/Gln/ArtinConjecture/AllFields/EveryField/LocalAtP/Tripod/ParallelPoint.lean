import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RootAndOrigins
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.TripodDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}

theorem point (B : Bases O A) (C : Type) [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C] {v : D.K.Prime} (hv : v.place ∈ A.set) :
    ∃ ω, IsOrigin (d₃ D) B.toRoots 0 ω ∧ ∀ᶠ S in far A, ∀ f ∉ B.Z 0 (2 * D.b) 0 S, ∀ f₃ ∉ ω, ∃ g ∉ genericParallelLegIdeal O D,
    ∀ v₀ : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C, Module.Finite O v₀.range → genericParallelLegIdeal O D ≤ RingHom.ker v₀ → v₀ g ≠ 0 →
    ∀ X : Set (PlainUniversalRingEmpty O D (2 * D.b)), X.Countable → (∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), Disjoint X 𝔓) →
    ∃ (N : Num O C) (z : U₃ O D →ₐ[O] N.Λ), plainSolutionIdeal O (d₃ D) D.F S ≤ RingHom.ker z ∧ Shape 0 z ∧ z f₃ ≠ 0 ∧
      Spread (((u₃ O D).map z).charpoly (d₃ D) (frob v)) ∧ B.Z 0 _ 0 S ≤ RingHom.ker (z.comp (leg O D (ab D))) ∧ z (leg O D (ab D) f) ≠ 0 ∧
      B.General S v₀ X (z.comp (leg O D (vx D 0))) ∧ B.General S v₀ X (z.comp (leg O D (vx D 2))) := by
  obtain ⟨Δ₀, ω₀, h⟩ := EqualComponents.exists_diag O D
  obtain ⟨ω, o, ev⟩ := h.origin B.toRoots
  obtain ⟨𝔶, le, l, site⟩ := h.site B hv
  refine ⟨ω, o, (ev.and site).mono ?_⟩
  rintro S ⟨⟨Δ, lω, q, ge, co, least⟩, H⟩ f hf f₃ h₃
  obtain ⟨𝔓, lΔ, pr, Z, G⟩ := H.locus q ge (least H.smooth.prime (EqualComponents.tripleSolutionIdeal_le_iff.1 H.smooth.mem).1 le l) (by rw [co, h.comap])
    fun v i k ne => (o.avoids v ne).imp fun _ => mt (lω ·)
  rw [Z] at hf ⊢
  obtain ⟨r, hr, dv⟩ := EqualComponents.exists_multiple (b := leg O D (ab D) f) pr (fun m => h₃ (lω (lΔ m))) hf (parameters₂ (u₃ O D))
  obtain ⟨g, hg, G⟩ := G r hr
  refine ⟨g, hg, fun v₀ fin gen ne X c dj => ?_⟩
  obtain ⟨𝔔, l₁, l₂, ne, F⟩ := G _ (RingHom.ker_isPrime v₀) (by rw [RingHom.mem_ker, map_natCast]; exact NeZero.ne _) gen ne
  obtain ⟨N, z, _, k, ne, s, a⟩ := F.point fin (l₁.trans le) hv c dj ne
  obtain ⟨d₁, d₂, d₃⟩ := dv _ ne
  exact ⟨N, z, (EqualComponents.tripleSolutionIdeal_le_iff.1 F.mem).1.trans k, EqualComponents.shape (F.mem.trans k) fun q e => h.free q (by rw [← co, Ideal.mem_comap, EqualComponents.tp_pr_eq_prm]; exact lΔ (d₃ q e)), d₁, s,
    fun _ m => k (l₂ m), d₂, a 0 (.inl rfl), a 2 (.inr rfl)⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions
