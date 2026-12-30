import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.QuadraticExtensionCase
import Gln.ArtinConjecture.GaloisFields.NumberFields.CompositeTower.BadPrimesFinite

set_option autoImplicit false

open scoped NumberField
open DworkFamily.St ArtinGalois.Data ArtinGalois.BNodes ArtinGalois.BNodes3

noncomputable section

set_option maxHeartbeats 800000 in
theorem ArtinGalois.BNodes31.linkTheoremQuadraticExtension_holds : ArtinGalois.BNodes31.LinkTheoremQuadraticExtension := by
  unfold ArtinGalois.BNodes31.LinkTheoremQuadraticExtension
  intro k0 C h91 hDE hCEx hSL hLS hI6 hB83
  unfold ArtinGalois.BNodes31.TheoremB0_1kL
  intro p _ d1 d2 d3 d4 K0 hL3 hκ hEmb hQ hSol _
  have hbad := ArtinGaloisProofs.CyclicTowerSteps.bad_finite d4
  set S0 : Finset ℕ := insert p hbad.toFinset with hS0
  have hpr : p.Prime := Fact.out
  have hk : d2.k ≤ d2.k' := by unfold I2.k'; exact le_sup_left
  have core : ∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S0 →
      ∃ (m : ℕ) (t : ℕ → Fld), 0 < m ∧ ArtinGalois.BEnd.CycTower T T' (K0 ⊔ d2.k') m t ∧
        ∃ (_ : NumberField (t m)) (S : RamanujanSelberg.RealIsobaricSum (t m)), ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl (t m)), P.IsMaximal →
          (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 (t m)) → ArtinGalois.Aut.Matches d3.ι S d4.r P v := by
    intro T T' hTp hTS
    have hram := ArtinGaloisProofs.FinitelyManyRamified.finite_ramified (K0 ⊔ d2.k') inferInstance
    have hgood : ∀ l ∈ T, UnrIn (d1.L ⊔ d2.k') l ∧ ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal →
        ArtinGalois.Aut.Unr w d4.f.φ := by
      intro l hl
      by_contra hn
      exact Finset.disjoint_left.1 hTS hl
        (Finset.mem_insert_of_mem (hbad.mem_toFinset.2 ⟨hTp l hl, hn⟩))
    let d5 : I5 d4 :=
      { T := T
        T' := T'.filter Nat.Prime ∪ hram.toFinset
        prime := by
          intro l hl
          rcases Finset.mem_union.1 hl with h | h
          · exact hTp l h
          · rcases Finset.mem_union.1 h with h' | h'
            · exact (Finset.mem_filter.1 h').2
            · exact (hram.mem_toFinset.1 h').1
        pT := fun h => Finset.disjoint_left.1 hTS h (Finset.mem_insert_self _ _)
        unrT := fun l hl => (hgood l hl).1
        unrπ := fun l hl => (hgood l hl).2 }
    obtain ⟨d6, hd6⟩ := hCEx p d1 d2 d3 d4 d5 hL3 hκ
    obtain ⟨d7⟩ := ((hDE.2.2 p d1 d2 d3 d4 d5).2 d6).1
    obtain ⟨d8, hC⟩ := hd6 d7
    obtain ⟨d9, hd9⟩ := hSL p d1 d2 d3 d4 d5 d6 d7 d8
    obtain ⟨E0, hE0, hB⟩ := hB83 p d1 d2 d3 d4 d5 d6 d7 d8 d9 ⟨hκ, hC⟩ hEmb
    obtain ⟨d10⟩ := (((((hDE.2.2 p d1 d2 d3 d4 d5).2 d6).2 d7).2 d8).2 d9).1
    obtain ⟨S, x0, x1, r0, r1, hE, hAt⟩ := hd9 E0 hE0 d10
    obtain ⟨m, t, hm, hct, htm⟩ := ArtinGaloisProofs.CyclicTowerSteps.cyc_tower (hI6 p d1 d2 d3 d4 d5 d6) d7 d9 K0 hQ inferInstance T'
      (fun l hl hlT => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hlT, hl⟩))
      (fun l hl hlT => by
        by_contra hu
        exact hlT (Finset.mem_union_right _ (hram.mem_toFinset.2 ⟨hl, hu⟩)))
    refine ⟨m, t, hm, hct, ?_⟩
    rw [htm]
    have nf : NumberField (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt : Fld) :=
      { to_finiteDimensional := by
          have := d1.fdL
          have : FiniteDimensional ℚ d6.Mt := (hI6 p d1 d2 d3 d4 d5 d6).1.1.2.1
          have : FiniteDimensional ℚ (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt : Fld) :=
            ArtinGaloisProofs.CyclicTowerSteps.fd_le (le_of_eq htm.symm) (by
              have h0 : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := by
                have := d1.fdQ
                have : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
                have : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
                unfold I7.frakKPlus; infer_instance
              have hfF : FiniteDimensional ℚ d9.F := ArtinGaloisProofs.CyclicTowerSteps.tower_fd d9.tower h0 d9.m le_rfl
              have : FiniteDimensional ℚ (d9.F ⊔ d6.Mt : Fld) := inferInstance
              exact ArtinGaloisProofs.CyclicTowerSteps.fd_le (le_of_eq htm) (by
                have : FiniteDimensional ℚ (K0 ⊔ d2.k' : Fld) := inferInstance
                have : FiniteDimensional ℚ (K0 ⊔ d2.k : Fld) :=
                  ArtinGaloisProofs.CyclicTowerSteps.fd_le (sup_le_sup_left hk _) inferInstance
                infer_instance))
          exact this }
    obtain ⟨Sm, hSm⟩ := hB d10 S x0 x1 r0 r1 hE hAt K0 hQ hSol
    refine ⟨nf, Sm, fun P v hP hp hv => ?_⟩
    obtain ⟨h, hiso⟩ := hAt.i1
    have hle : d2.k ⊔ d9.F ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt :=
      sup_le (le_sup_right.trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)
    exact ArtinGaloisProofs.CyclicTowerSteps.matches_cast h d4.r
      (ArtinGaloisProofs.CyclicTowerSteps.matches_conj (ArtinGaloisProofs.CyclicTowerSteps.gal_anti hle) hiso (hSm P v hP hp hv))
  have htc : IsTotallyComplexField (K0 ⊔ d2.k') := ArtinGaloisProofs.b1_b91.totallyComplex_mono le_sup_right (ArtinGaloisProofs.CyclicTowerSteps.totallyComplex_k_prime d2)
  have hrep : IsRep (K0 ⊔ d2.k') d4.r := by
    have := d4.cm
    exact ArtinGaloisProofs.b1_b91.rep_mono (hk.trans le_sup_right) d4.linked.bel.2.1
  have huA : ∀ P : Ideal Zb, P.IsMaximal → Off S0 P → RegularReciprocity.St.UnrAt (K0 ⊔ d2.k') P d4.r := by
    intro P hP hoff
    obtain ⟨l, hl, hlP⟩ := ArtinGaloisProofs.b1_b91.prime_in (K0 ⊔ d2.k') hP
    have hlS : l ∉ S0 := fun h => hoff l h hl hlP
    have hpP : (p : Zb) ∉ P := hoff p (Finset.mem_insert_self _ _) hpr
    obtain ⟨m, t, -, hct, nf, S, hS⟩ := core {l} ∅ (by simpa using hl) (Finset.disjoint_singleton_left.2 hlS)
    have hM := hS P (ArtinGaloisProofs.b1_b91.pl (t m) P hP) hP hpP rfl
    intro g hg
    have hgt : g ∈ Gal (t m) := ArtinGaloisProofs.CyclicTowerSteps.tower_split hct (Finset.mem_singleton_self l) ⟨hP, hlP⟩
      (ArtinGaloisProofs.b1_b91.inertia_le_decomposition₂ hg.1) hg.2 m le_rfl
    exact hM.2.2.2.1 g ⟨hg.1, hgt⟩
  obtain ⟨S, hS⟩ := h91 p d4.f.n d3.ι (K0 ⊔ d2.k') S0 d4.r htc hrep huA (fun T T' hTp hTS => by
    obtain ⟨m, t, hm, hct, nf, S, hS⟩ := core T T' hTp hTS
    refine ⟨m, t, hm, hct, nf, S, fun P v hP hPT hv => ?_, {p}, fun P v hP hoff hv => ?_⟩
    · obtain ⟨l, hlT, hlP⟩ := hPT
      have hlp : l ∉ ({p} : Finset ℕ) := fun h =>
        Finset.disjoint_left.1 hTS hlT (by rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_self _ _)
      exact hS P v hP (ArtinGaloisProofs.b1_b91.over_off hP (hTp l hlT) hlP hlp p (Finset.mem_singleton_self p) hpr) hv
    · exact hS P v hP (hoff p (Finset.mem_singleton_self p) hpr) hv)
  refine ⟨S, fun P v hP hpP hv hunr => hS P v hP ?_ hv⟩
  intro q hq hqp hqP
  rcases Finset.mem_insert.1 hq with rfl | hq'
  · exact hpP hqP
  · exact (hbad.mem_toFinset.1 hq').2 (hunr q hqp hqP)
