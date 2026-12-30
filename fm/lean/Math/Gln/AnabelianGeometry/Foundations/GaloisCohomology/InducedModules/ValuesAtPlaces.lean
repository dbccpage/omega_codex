import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace FiniteCoefficientResidues

def bEv {G : Type} [Group G] (H : Subgroup G) {B : Type} [AddCommGroup B]
    (ch : H →* Multiplicative B) (x : G) : B := by
  classical exact if h : x ∈ H then Multiplicative.toAdd (ch ⟨x, h⟩) else 0

theorem bStruct {l k : ℕ} (hl : l.Prime) (B : Type) [AddCommGroup B] [Finite B]
    (hk : ∀ x : B, (l ^ k) • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℕ), Nonempty (B ≃+ ((i : ι) → ZMod (l ^ c i))) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite B
  have hdvd : ∀ i, p i ^ e i ∣ l ^ k := by
    intro i
    have h1 := hk (φ.symm (DirectSum.of (fun i => ZMod (p i ^ e i)) i 1))
    have h2 : DirectSum.of (fun i => ZMod (p i ^ e i)) i ((l ^ k) • (1 : ZMod (p i ^ e i))) = 0 := by
      rw [map_nsmul]
      have := congrArg φ h1
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at this
      exact this
    have h3 : (l ^ k) • (1 : ZMod (p i ^ e i)) = 0 :=
      DirectSum.of_injective (β := fun i => ZMod (p i ^ e i)) i (by rw [h2, map_zero])
    rw [nsmul_eq_mul, mul_one] at h3
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h3)
  choose c hc using fun i => (Nat.dvd_prime_pow hl).1 (hdvd i)
  exact ⟨ι, hι, c, ⟨φ.trans ((DirectSum.addEquivProd _).trans
    (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hc i).2).toAddEquiv))⟩⟩

theorem evComp {G : Type} [Group G] (H : Subgroup G) {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (ch : H →* Multiplicative B) (q : B →+ C) (x : G) :
    bEv H ((AddMonoidHom.toMultiplicative q).comp ch) x = q (bEv H ch x) := by
  unfold bEv; split_ifs <;> simp

theorem evZ {G : Type} [Group G] (H : Subgroup G) {n : ℕ} (ch : H →* Multiplicative (ZMod n)) (x : G) :
    sdEval H ch x = bEv H ch x := rfl

theorem resB {l : ℕ} (D : SdDatum l) (hl : l.Prime) (hR : sdRes D) (H : Subgroup D.E)
    (hH : IsOpen (H : Set D.E)) (R : Finset (Option (Fin D.r) × D.E)) (hRR : sdReps (sdGen D) H R)
    {k : ℕ} (B : Type) [AddCommGroup B] [Finite B] (hk : ∀ x : B, (l ^ k) • x = 0) :
    (∀ ch : H →* Multiplicative B, IsOpen (ch.ker : Set H) →
        ∑ x ∈ R, bEv H ch (placeElement₂ H (sdGen D x.1) x.2) = 0) ∧
    (∀ f : Option (Fin D.r) × D.E → B, ∑ x ∈ R, f x = 0 →
        ∃ ch : H →* Multiplicative B, IsOpen (ch.ker : Set H) ∧
          ∀ x ∈ R, bEv H ch (placeElement₂ H (sdGen D x.1) x.2) = f x) := by
  classical
  obtain ⟨ι, hι, c, ⟨e⟩⟩ := bStruct (k := k) hl B hk
  let pr : ∀ j, B →+ ZMod (l ^ c j) := fun j => (Pi.evalAddMonoidHom _ j).comp e.toAddMonoidHom
  have hpr : ∀ j b, pr j b = e b j := fun _ _ => rfl
  constructor
  · intro ch hch
    have hz : ∀ j, pr j (∑ x ∈ R, bEv H ch (placeElement₂ H (sdGen D x.1) x.2)) = 0 := by
      intro j
      rw [map_sum]
      have hop : IsOpen (((AddMonoidHom.toMultiplicative (pr j)).comp ch).ker : Set H) :=
        Subgroup.isOpen_mono (fun x hx => by
          simp only [MonoidHom.mem_ker] at hx ⊢
          rw [MonoidHom.comp_apply, hx, map_one]) hch
      have := (hR (c j) H hH R hRR).1 ((AddMonoidHom.toMultiplicative (pr j)).comp ch) hop
      simpa only [evZ, evComp] using this
    have : e (∑ x ∈ R, bEv H ch (placeElement₂ H (sdGen D x.1) x.2)) = 0 := by
      funext j; exact hz j
    exact (AddEquiv.map_eq_zero_iff e).1 this
  · intro f hf
    have hfj : ∀ j, ∑ x ∈ R, pr j (f x) = 0 := fun j => by rw [← map_sum, hf, map_zero]
    choose chj hop hval using fun j => (hR (c j) H hH R hRR).2 (fun x => pr j (f x)) (hfj j)
    let ch : H →* Multiplicative B :=
      { toFun := fun h => Multiplicative.ofAdd (e.symm (fun j => Multiplicative.toAdd (chj j h)))
        map_one' := by
          simp only [map_one, toAdd_one]
          rw [show (fun _ : ι => (0 : ZMod _)) = (0 : (j : ι) → ZMod (l ^ c j)) from rfl, map_zero]
          rfl
        map_mul' := fun a b => by
          simp only [map_mul, toAdd_mul]
          rw [show (fun j => Multiplicative.toAdd (chj j a) + Multiplicative.toAdd (chj j b)) =
            (fun j => Multiplicative.toAdd (chj j a)) + (fun j => Multiplicative.toAdd (chj j b)) from rfl,
            map_add]
          rfl }
    have hker : (⨅ j, (chj j).ker) ≤ ch.ker := by
      intro h hh
      simp only [Subgroup.mem_iInf, MonoidHom.mem_ker] at hh
      simp only [MonoidHom.mem_ker]
      show Multiplicative.ofAdd (e.symm (fun j => Multiplicative.toAdd (chj j h))) = 1
      simp only [hh, toAdd_one]
      rw [show (fun _ : ι => (0 : ZMod _)) = (0 : (j : ι) → ZMod (l ^ c j)) from rfl, map_zero]
      rfl
    refine ⟨ch, Subgroup.isOpen_mono hker ?_, ?_⟩
    · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hop
    · intro x hx
      apply e.injective
      funext j
      rw [← hpr, ← hpr, ← hval j x hx, evZ]
      unfold bEv
      split_ifs with h
      · show pr j (e.symm _) = _
        rw [hpr, AddEquiv.apply_symm_apply]
      · exact map_zero _

end FiniteCoefficientResidues
end G
end PadicSections

end
