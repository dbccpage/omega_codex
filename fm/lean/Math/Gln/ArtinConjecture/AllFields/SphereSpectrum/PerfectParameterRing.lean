import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectParameterRingLemmas
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open MonoidAlgebra

theorem exists_perfect_point (p : ℕ) [Fact p.Prime] {k κ I : Type} [Field k] [CharP k p] [PerfectRing k p] [Field κ] {D : I → Type}
    [∀ i, CommGroup (D i)] (pg : ∀ i, IsPGroup p (D i)) {s : ℕ} (t : Fin s → ∀ i, D i)
    (gen : ∀ i, Subgroup.closure (Set.range (t · i)) = ⊤) (x : (∀ i, MonoidAlgebra k (D i)) →+* κ) :
    ∃ (P : Type) (_ : CommRing P) (_ : IsLocalRing P) (_ : CharP P p) (_ : PerfectRing P p) (a : k →+* P) (u : Fin s → Pˣ)
      (κ' : Type) (_ : Field κ') (_ : IsAlgClosed κ') (b : κ →+* κ') (ξ : (∀ i, MonoidAlgebra P (D i)) →+* κ'),
      (∀ f, ξ (fun i => mapRingHom _ a (f i)) = b (x f)) ∧ ∀ j, ξ (fun i => single (t j i) 1) = ξ fun _ => single 1 (u j : P) := by
  obtain ⟨G, _, ι, inj, bij, root⟩ := Point.exists_roots p s
  obtain ⟨P, _, _, _, _, a, u, lift⟩ := Point.exists_perfect k bij
  choose E _ j f pgE injE comm using fun i => Point.exists_pushout inj root (pg i)
    (Fintype.linearCombination ℤ fun l => Additive.ofMul (t l i)).toAddMonoidHom.toMultiplicativeLeft
  choose φ ha hu using fun i => lift (E i) (pgE i) (f i)
  choose r one mul using fun i => Point.exists_retraction k (injE i)
  obtain ⟨κ', _, _, b, y, hy⟩ := Point.exists_point
    (RingHom.pi fun i => (mapDomainRingHom k (j i)).comp (Pi.evalRingHom (fun i => MonoidAlgebra k (D i)) i))
    (fun z i => r i (z i)) (fun _ _ => funext fun i => map_add _ _ _) (fun _ _ => funext fun i => mul i _ _) (funext one) x
  have (i : I) : ∃ Φ : MonoidAlgebra P (D i) →+* MonoidAlgebra k (E i), ∀ d c, Φ (single d c) = φ i c * single (j i d) 1 :=
    ⟨liftNCRingHom (φ i) ((of k _).comp (j i)) fun _ _ => .all _ _, by simp⟩
  choose Φ hΦ using this
  refine ⟨P, ‹_›, ‹_›, ‹_›, ‹_›, a, fun l => u.toHomUnits (ι (.ofAdd (Pi.single l 1))), κ', ‹_›, ‹_›, b,
    y.comp (RingHom.pi fun i => (Φ i).comp (Pi.evalRingHom (fun i => MonoidAlgebra P (D i)) i)),
    fun z => .trans (congrArg y (funext fun i => ?_)) (hy z), fun l => congrArg y (funext fun i => ?_)⟩
  · exact RingHom.congr_fun (f := (Φ i).comp (mapRingHom _ a)) (g := mapDomainRingHom k (j i))
      (ringHom_ext (by simp [hΦ, ha]) (by simp [hΦ])) (z i)
  · simp [hΦ, hu, comm]

end ArtinAllFields.SphereSpectrum
