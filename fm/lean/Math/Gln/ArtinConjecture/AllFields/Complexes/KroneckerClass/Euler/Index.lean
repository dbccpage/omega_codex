import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
noncomputable section
namespace ArtinAllFields.Kron
open NumberField
open ArtinSoluble.Z.K (Af Pl idem box)
open ArtinSoluble.Z.K.Ad
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {p d : ℕ} [hp : Fact p.Prime] {P : Set (Pl K)}

theorem EulerLocalisation.half_compl (side : IsSide p d P) : ∏ᶠ w ∈ Pᶜ, FinitePlace.mk w (p : K) = ((p : ℝ) ^ d)⁻¹ := by
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have fin : (Function.mulSupport fun w : Pl K => FinitePlace.mk w (p : K)).Finite :=
    Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn (FinitePlace.hasFiniteMulSupport p0)
  have all : ∏ᶠ w : Pl K, FinitePlace.mk w (p : K) = _ :=
    (finprod_comp_equiv (f := fun w : FinitePlace K => w (p : K)) FinitePlace.equivHeightOneSpectrum.symm).trans
      (FinitePlace.prod_eq_inv_abs_norm p0)
  have := finprod_mem_union' (disjoint_compl_right (a := P)) (fin.inter_of_right _) (fin.inter_of_right _)
  rw [Set.union_compl_self, finprod_mem_univ, all, side.half] at this
  refine mul_left_cancel₀ (a := ((p : ℝ) ^ d)⁻¹) (by have := hp.out.pos; positivity) (this.symm.trans ?_)
  rw [← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap, side.rank]
  simp [two_mul, pow_add]

theorem EulerLocalisation.index_eq {S : J → Set (Pl K)} (hS : ∀ j, ∏ᶠ w ∈ S j, FinitePlace.mk w (p : K) = ((p : ℝ) ^ d)⁻¹) {M : K} (M0 : M ≠ 0)
    {L : AddSubgroup (J → K)} (hL : ∀ u, u ∈ L ↔ ∀ j, ∀ w ∈ S j, w.valuation K (u j) ≤ w.valuation K M) :
    L.relIndex (L.comap (nsmulAddMonoidHom p)) = p ^ (Fintype.card J * d) := by
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨q, rfl⟩ : ∃ q, M = q * p := ⟨M / p, by field_simp⟩
  have q0 := left_ne_zero_of_mul M0
  have can : ∀ {q : K}, q ≠ 0 → ∀ (w : Pl K) (a b : K), w.valuation K (q * a) ≤ w.valuation K (q * b) ↔ w.valuation K a ≤ w.valuation K b :=
    fun h w a b => by rw [map_mul, map_mul]; exact mul_le_mul_iff_right₀ ((Valuation.pos_iff _).2 h)
  have m1 : ∀ u : J → K, q • u ∈ L ↔ ∀ j, ∀ w ∈ S j, w.valuation K (u j) ≤ w.valuation K p := fun u => by
    simp only [hL, Pi.smul_apply, smul_eq_mul, can q0]
  have m2 : ∀ u : J → K, q • u ∈ L.comap (nsmulAddMonoidHom p) ↔ ∀ j, ∀ w ∈ S j, w.valuation K (u j) ≤ 1 := fun u => by
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, smul_comm, m1]
    refine forall₃_congr fun j w _ => ?_
    simpa using can p0 w (u j) 1
  choose I hI nI using fun j => exists_ideal (S j) (m := (p : 𝓞 K)) (Nat.cast_ne_zero.2 hp.out.ne_zero)
  let f : (J → 𝓞 K) →+ J → K := .mk' (fun a => q • fun j => (a j : K)) fun a b => by ext; simp [mul_add]
  have e1 : L.comap (nsmulAddMonoidHom p) = L ⊔ f.range := by
    refine le_antisymm (fun u hu => ?_) (sup_le (fun l hl => L.nsmul_mem hl p) ?_)
    · obtain ⟨u, rfl⟩ : ∃ x, u = q • x := ⟨q⁻¹ • u, (smul_inv_smul₀ q0 u).symm⟩
      rw [m2] at hu
      obtain ⟨a, ha⟩ := approx_box (fun j => idem (S j) * algebraMap K _ (u j)) p0
      replace ha := fun j w => mem_box.1 ha j w trivial
      choose b hb using fun j => of_alg_mem (x := a j) fun w => by
        have := (val w).map_add_le (y := idem (S j) * algebraMap K _ (u j)) ((ha j w).trans (w.valuation_le_one (K := K) (p : 𝓞 K))) (by
          rw [map_mul, val_alg, val_eq, ev_idem]
          split_ifs with h <;> simp [hu j w, h])
        rwa [sub_add_cancel] at this
      refine AddSubgroup.mem_sup.2 ⟨q • (u - a), (m1 _).2 fun j w hw => le_of_eq_of_le ?_ (ha j w), _, ⟨b, rfl⟩, by simp [f, hb, smul_sub]⟩
      rw [Pi.sub_apply, Valuation.map_sub_swap, ← val_alg, val_eq, val_eq]
      simp [ev_idem, hw]
    · rintro _ ⟨a, rfl⟩
      exact (m2 _).2 fun j w _ => w.valuation_le_one _
  have e2 : L.comap f = .pi .univ fun j => (I j).toAddSubgroup := by
    ext a
    exact (m1 _).trans ⟨fun h j _ => (hI j _).2 (h j), fun h j => (hI j _).1 (h j trivial)⟩
  have e3 : ∀ j, (I j).toAddSubgroup.index = p ^ d := fun j => by
    have := nI j
    rw [show ((p : 𝓞 K) : K) = p from rfl, hS, inv_mul_eq_one₀ (by have := hp.out.pos; positivity)] at this
    show (I j).absNorm = p ^ d
    exact_mod_cast this.symm
  rw [e1, AddSubgroup.relIndex_sup_left, ← AddSubgroup.index_comap, e2, AddSubgroup.index_pi]
  simp [e3, pow_mul']
end ArtinAllFields.Kron
