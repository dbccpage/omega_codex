import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {v : F.Prime}

theorem mem_of_dual {G ι : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Fintype ι] [DecidableEq ι]
    (l : ι → G →ₜ* Multiplicative ℤ_[p]) (g : ι → G) (d : ∀ i j, l i (g j) = .ofAdd (if i = j then 1 else 0))
    {H : Subgroup G} (c : IsClosed (H : Set G)) (hg : ∀ i, g i ∈ H) (hk : ∀ x, (∀ i, l i x = 1) → x ∈ H) (x : G) : x ∈ H := by
  let L : G →* ι → Multiplicative ℤ_[p] := .pi fun i => (l i).toMonoidHom
  have (a : ι → ℤ_[p]) : (fun i => .ofAdd (a i)) ∈ H.map L := by
    refine (DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p)).induction_on a ?_ fun m => ?_
    · exact (c.isCompact.image (continuous_pi fun i => continuous_toAdd.comp (l i).continuous)).isClosed
    convert (H.map L).prod_mem fun j (_ : j ∈ Finset.univ) => pow_mem (Subgroup.mem_map_of_mem L (hg j)) (m j) with i
    apply Multiplicative.toAdd.injective
    simp [L, d]
  obtain ⟨y, hy, e⟩ := this fun i => (l i x).toAdd
  refine (H.mul_mem_cancel_left (inv_mem hy)).1 (hk _ fun i => ?_)
  rw [map_mul, map_inv, inv_mul_eq_one]; exact congrFun e i

variable (F) in
theorem exists_gamma : ∃ γ : F.G, ∀ H : Subgroup F.G, IsClosed (H : Set F.G) → γ ∈ H → (∀ g, F.ε g = 1 → g ∈ H) → ∀ g, g ∈ H := by
  obtain ⟨c, h, s, -, k, -⟩ := F.exists_cyc
  obtain ⟨m, cc, -⟩ := (wildLev F).mem_homs_padic.1 (h _)
  obtain ⟨γ, e⟩ := s 1
  exact ⟨γ, fun H cl hγ hΓ => mem_of_dual (ι := Unit) (fun _ => ⟨.mk' (fun g => .ofAdd (c g)) m, cc⟩) (fun _ => γ)
    (fun _ _ => e) cl (fun _ => hγ) fun x hx => hΓ x ((k x).1 (hx ()))⟩

theorem exists_gens (h : Wild v ∨ Deep v) : ∃ (m : ℕ) (g : Fin m → Dec v), m = (if Wild v then v.place.locDeg F.G else 1) + 1 ∧
    ∀ H : Subgroup F.G, IsClosed (H : Set F.G) → F.F1 → (∀ i, ↑(g i) ∈ H) → (Wild v → Tors v ⊆ H) → Dec v ≤ H := by
  by_cases hF : F.F1
  swap; · exact ⟨_, 1, rfl, fun _ _ a => absurd a hF⟩
  rcases h with h | h
  · obtain ⟨B⟩ := nonempty_locBasis hF h
    have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1
      (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact
    exact ⟨_, B.g, by rw [if_pos h], fun H c _ hg ht x hx => mem_of_dual B.l B.g B.dual (H := H.subgroupOf (Dec v))
      (c.preimage continuous_subtype_val) hg (fun y e => ht h ((B.tors y).2 e)) ⟨x, hx⟩⟩
  refine ⟨2, ![⟨_, tau_mem h.not_wild⟩, ⟨_, frob_mem v⟩], by rw [if_neg h.not_wild], fun H c _ hg _ x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := h.marked.toIsOver.D_le (isClosed_map_subtype c) ⟨_, hg 0, rfl⟩ ⟨_, hg 1, rfl⟩ ⟨hx, x.2⟩
  exact (Subtype.ext e : y = x) ▸ hy

theorem sum_gens (S : F.Lev) : ∑ v ∈ S.primes, (if Wild v then v.place.locDeg F.G else 1) = 2 * F.d + tamePrimeCount S.primes := by
  rw [Finset.sum_ite, show S.primes.filter Wild = (wildLev F).primes by ext v; simpa [mem_wildLev] using (Wild.mem · S),
    ← Finset.sum_fiberwise (wildLev F).primes up]
  simp only [sum_locDeg]
  simp [tamePrimeCount]

theorem exists_lev (S : F.Lev) (Q : Finset F.Prime) : ∃ T : F.Lev, T.primes = S.primes ∪ Q := by
  induction Q using Finset.induction with
  | empty => exact ⟨S, by simp⟩
  | insert w Q _ h => obtain ⟨T, e⟩ := h; exact ⟨T.add w.place, by simp [T.primes_add, e]⟩

theorem isCont_surj {A B X T : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B] [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] [TopologicalSpace T] (s : Function.Surjective (algebraMap A B)) {h : T → X} :
    IsCont A h ↔ IsCont B h := by
  have := IsLocalHom.of_surjective _ s
  refine ⟨fun a => a.extend (IsCont.jacobson_le _), fun ⟨N, f, m, c⟩ => ⟨N.restrictScalars A, f.restrictScalars_of_surjective s, m,
    fun n t => (c n t).mono fun t' a => ?_⟩⟩
  rwa [← Ideal.smul_restrictScalars, Ideal.map_pow, ringJacobson_eq_maximalIdeal, map_maximalIdeal_of_surjective _ s,
    ← ringJacobson_eq_maximalIdeal]

end ArtinAllFields.Gal.Det
