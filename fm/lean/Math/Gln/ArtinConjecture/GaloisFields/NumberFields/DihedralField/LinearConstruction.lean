import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SignModule

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise Matrix
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_i6lin

theorem main (hB : ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses) (hC : CharactersWithLocalConditions.Chebotarev) (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1)
    (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) : ∃ d6 : I6 d5, ArtinGalois.BNodes15.One d6 := by
  classical
  have hp : p.Prime := Fact.out
  have hp7 := d3.ge7
  have hp2 : p ≠ 2 := by omega
  have := d1.fdL
  have := ArtinGaloisProofs.b1_b21.fd_cyc p hp.pos
  set N : Fld := ((d1.L ⊔ d2.k') ⊔ cyc p) ⊔ d2.kp with hN
  have hFsN : (d1.L ⊔ d2.k') ⊔ cyc p ≤ N := le_sup_left
  have hkN : d2.k' ≤ N := le_sup_right.trans (le_sup_left.trans hFsN)
  have hcN : cyc p ≤ N := le_sup_right.trans hFsN
  have hkpN : d2.kp ≤ N := le_sup_right
  have hl1N : sqrtF (d2.l1 : ℚ) ≤ N := (le_sup_right : sqrtF (d2.l1 : ℚ) ≤ d2.k').trans hkN
  obtain ⟨l6, Q, hl6, hl6B, hl6p, hQ, hlQ, hunr, hspl, hdec, hdvd⟩ :=
    exists_prime_split_dvd_sub_one hC N hcN (d5.T ∪ d5.T') d5.prime
  have hl6T : l6 ∉ d5.T := fun h => hl6B (Finset.mem_union_left _ h)
  have hl6T' : l6 ∉ d5.T' := fun h => hl6B (Finset.mem_union_right _ h)
  have hNkp : ∀ g ∈ Gal N, g ∈ Gal d2.kp := fun g hg => CharactersWithLocalConditions.Gal_anti hkpN hg
  have hNω : ∀ g ∈ Gal N, d2.ω g = 1 := fun g hg => ArtinGaloisProofs.DihedralCocycleKernel.omega_fix (CharactersWithLocalConditions.Gal_anti hl1N hg)
  have hinN : ∀ P, Over l6 P → ∀ g ∈ Ine P, g ∈ Gal N := fun P hP g hg =>
    CharactersWithLocalConditions.mem_Gal.2 fun x hx => by simpa using hunr P hP.1 hP.2 g hg 1 x hx
  have := hQ.isPrime
  obtain ⟨χ, hχadd, ⟨F1, hF1, hχc⟩, g0, hg0I, hg0χ⟩ := ArtinGaloisProofs.b1_b21.ram_char p l6 hp hl6 hdvd Q hlQ
  have hg0N := hinN Q ⟨hQ, hlQ⟩ g0 hg0I
  have hyp406 := hNkp g0 hg0N
  have hg0ω := hNω g0 hg0N
  have hg0D : g0 ∈ DecompositionGroupAt Q ⊓ Gal d2.kp := ⟨CharactersWithLocalConditions.Ine_le_Dec Q hg0I, hyp406⟩
  have hTT : ∀ l ∈ d5.T ∪ {p, l6}, l.Prime := by
    intro l hl
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with h | rfl | rfl
    · exact d5.prime l (Finset.mem_union_left _ h)
    · exact hp
    · exact hl6
  obtain ⟨R, hRm, hRd, hRall⟩ := ArtinGaloisProofs.b1_b21.exists_reps d2.kp (d5.T ∪ {p, l6}) hTT
  let R' := R.filter (fun P => ¬ LieOverSamePlace d2.kp P Q)
  let Z : Finset PlaceOfAlgebraicClosure := insert (Sum.inl Q) (R'.image Sum.inl)
  have hmax : ∀ v ∈ Z, ∀ P, v = Sum.inl P → P.IsMaximal := by
    intro v hv P hvP
    subst hvP
    rcases Finset.mem_insert.1 hv with h | h
    · rw [Sum.inl.inj h]; exact hQ
    · obtain ⟨P', hP', e⟩ := Finset.mem_image.1 h
      rw [← Sum.inl.inj e]; exact (hRm P' (Finset.mem_filter.1 hP').1).1
  have hd : ∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace d2.kp v v' → v = v' := by
    intro v hv v' hv' hs
    rcases Finset.mem_insert.1 hv with rfl | h <;> rcases Finset.mem_insert.1 hv' with rfl | h'
    · rfl
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 h'
      exact absurd (samePl_symm (show LieOverSamePlace d2.kp Q P' from hs)) (Finset.mem_filter.1 hP').2
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 h
      exact absurd (show LieOverSamePlace d2.kp P' Q from hs) (Finset.mem_filter.1 hP').2
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 h
      obtain ⟨P'', hP'', rfl⟩ := Finset.mem_image.1 h'
      rw [hRd P' (Finset.mem_filter.1 hP').1 P'' (Finset.mem_filter.1 hP'').1 hs]
  have hcoc : ∀ v ∈ Z, IsContinuousOneCocycle (rho d2 p) (DecompositionGroupAt₂ d2.kp v) (cv Q χ v) := by
    intro v _
    by_cases hvQ : v = Sum.inl Q
    · subst hvQ
      refine ⟨fun a ha b hb => ?_, ⟨F1, hF1, fun a _ h hh => ?_⟩⟩
      · have ha1 : d2.ω a = 1 := hNω a (hdec Q ⟨hQ, hlQ⟩ ha.1)
        funext i
        simp [cv, rho, Matrix.mulVec, dotProduct, hχadd, ha1]
      · funext i
        simp [cv, hχc a h hh.2]
    · refine ⟨fun a _ b _ => ?_, ⟨d2.kp, inferInstance, fun a _ h _ => ?_⟩⟩
      · rw [show cv Q χ v b = 0 from funext fun j => by simp [cv, hvQ], Matrix.mulVec_zero]
        funext i; simp [cv, hvQ]
      · funext i; simp [cv, hvQ]
  obtain ⟨c', hc', hcoh⟩ := hB d2.kp inferInstance p hp 1 (rho d2 p) (fun a _ b _ => rho_mul d2 a b)
    ⟨sqrtF (d2.l1 : ℚ), inferInstance, fun h hh => rho_one d2 (ArtinGaloisProofs.DihedralCocycleKernel.omega_fix hh.1)⟩
    (rho_cop d2 hp2) Z (cv Q χ) hmax hd hcoc
  set c : AbsGaloisRat → ZMod p := fun g => c' g 0 with hcdef
  have hcc : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, c (a * b) = c a + (d2.ω a : ZMod p) * c b := by
    intro a ha b hb
    have e := congrFun (hc'.1 a ha b hb) 0
    rw [Pi.add_apply, rho_mulVec] at e
    exact e
  obtain ⟨F2, hF2, hcF⟩ := hc'.2
  have hcont' : ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧
      ∀ a ∈ Gal d2.kp, ∀ g ∈ Gal d2.kp ⊓ Gal F1, c (a * g) = c a :=
    ⟨F2, hF2, fun a ha g hg => congrFun (hcF a ha g hg) 0⟩
  have hrep : ∀ P' ∈ R, ¬ LieOverSamePlace d2.kp P' Q → ∀ a ∈ DecompositionGroupAt P' ⊓ Gal d2.kp, d2.ω a = 1 → c a = 0 := by
    intro P' hP' hP'Q a ha ha1
    have hZ : (Sum.inl P' : PlaceOfAlgebraicClosure) ∈ Z :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP', hP'Q⟩))
    have hne : (Sum.inl P' : PlaceOfAlgebraicClosure) ≠ Sum.inl Q := fun e => hP'Q (by rw [Sum.inl.inj e]; rfl)
    obtain ⟨m, hm⟩ := hcoh _ hZ
    have e := congrFun (hm a ha) 0
    rw [Pi.sub_apply, Pi.sub_apply, rho_mulVec, ha1] at e
    simpa [cv, hne] using e
  have hcQ : ∀ a ∈ DecompositionGroupAt Q ⊓ Gal d2.kp, c a = χ a := by
    intro a ha
    have ha1 : d2.ω a = 1 := hNω a (hdec Q ⟨hQ, hlQ⟩ ha.1)
    obtain ⟨m, hm⟩ := hcoh _ (Finset.mem_insert_self _ _)
    have e := congrFun (hm a ha) 0
    rw [Pi.sub_apply, Pi.sub_apply, rho_mulVec, ha1] at e
    simp only [cv, if_true] at e
    simpa [sub_eq_zero] using e
  have hc0 : c g0 ≠ 0 := by rw [hcQ g0 hg0D]; exact hg0χ
  have hvan : ∀ P : Ideal Zb, P.IsMaximal → (∃ l ∈ d5.T ∪ {p, l6}, (l : Zb) ∈ P) → ¬ LieOverSamePlace d2.kp P Q →
      ∀ g ∈ DecompositionGroupAt P ⊓ Gal d2.kp, d2.ω g = 1 → c g = 0 := by
    intro P hP hl hPQ
    obtain ⟨P', hP'R, hPP'⟩ := hRall P hP hl
    have hP'Q : ¬ LieOverSamePlace d2.kp P' Q := fun h => hPQ (samePl_trans hPP' h)
    have := hP.isPrime
    have := (hRm P' hP'R).1.isPrime
    obtain ⟨τ, hτ, rfl⟩ := CharactersWithLocalConditions.trans_primes d2.kp P' P (samePl_symm hPP')
    exact vanish_conj d2 hcc hτ (hrep P' hP'R hP'Q)
  let M : Fld := ArtinGaloisProofs.DihedralCocycleKernel.M0 d2 c hcc
  have hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal d2.kp ∧ c g = 0 := fun g => by
    rw [show Gal M = ArtinGaloisProofs.DihedralCocycleKernel.Ker d2 c hcc from ArtinGaloisProofs.DihedralCocycleKernel.gal_M0 hcc hcont']
    exact Iff.rfl
  let Mt : Fld := M ⊔ ArtinGaloisProofs.DihedralFieldConstruction.QuadraticCharacterField d2
  have hMt : ∀ g, g ∈ Gal Mt ↔ g ∈ Gal d2.kp ∧ c g = 0 ∧ d2.ω g = 1 := fun g => by
    constructor
    · intro h
      have h' := (CharactersWithLocalConditions.Gal_sup M (ArtinGaloisProofs.DihedralFieldConstruction.QuadraticCharacterField d2)).le h
      have h2 := (ArtinGaloisProofs.DihedralFieldConstruction.mem_gal_quadraticCharacterField d2).1 h'.2
      exact ⟨h2.1, ((hM g).1 h'.1).2, h2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact (CharactersWithLocalConditions.Gal_sup M (ArtinGaloisProofs.DihedralFieldConstruction.QuadraticCharacterField d2)).ge
        ⟨(hM g).2 ⟨h1, h2⟩, (ArtinGaloisProofs.DihedralFieldConstruction.mem_gal_quadraticCharacterField d2).2 ⟨h1, h3⟩⟩
  refine ⟨{ l6 := l6
            new := ⟨hl6, hl6T, hl6T', fun P hP hlP g hg σ x hx => hunr P hP hlP g hg σ x (hFsN hx)⟩
            split := fun P hP hlP g hg σ x hx => hspl P hP hlP g hg σ x (sup_le hkN hcN hx)
            c := c
            cocyc := hcc
            cont := ⟨F2 ⊔ d2.kp, inferInstance, fun a ha h hh => by
              have h' := (CharactersWithLocalConditions.Gal_sup F2 d2.kp).le hh
              exact congrFun (hcF a ha h ⟨h'.2, h'.1⟩) 0⟩
            triv := fun l hl P hP => by
              refine ArtinGaloisProofs.DihedralFieldConstruction.cob hp2 (Gal d2.kp) (DecompositionGroupAt P) d2.ω c
                (fun a _ b _ => ArtinGaloisProofs.DihedralFieldConstruction.ω_mul d2 a b) (fun a _ => ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2 a) hcc ?_
              refine hvan P hP.1 ⟨l, ?_, hP.2⟩ fun h => ?_
              · rcases hl with h | rfl
                · exact Finset.mem_union_left _ h
                · simp
              · have h6 : (l6 : Zb) ∈ P := ArtinGaloisProofs.b1_b21.samePl_nat h hlQ
                have hlp : l.Prime := by
                  rcases hl with h' | rfl
                  · exact d5.prime l (Finset.mem_union_left _ h')
                  · exact hp
                have e := CharactersWithLocalConditions.prime_unique hP.1.ne_top hlp hl6 hP.2 h6
                rcases hl with h' | rfl
                · exact hl6T (e ▸ h')
                · exact hl6p e.symm
            ram := ⟨Q, ⟨hQ, hlQ⟩, fun ⟨m, hm⟩ => hc0 (by
              rw [hm g0 ⟨hg0I, hyp406⟩, hg0ω]; simp)⟩
            onto := onto_of d2 hcc hyp406 hg0ω hc0
            Mt := Mt
            hMt := hMt
            M := M
            hM := hM }, ?_⟩
  have key : ∀ P, Over l6 P → (∃ g ∈ Ine P, c g ≠ 0) → LieOverSamePlace d2.kp P Q := by
    rintro P hP ⟨g, hg, hcg⟩
    by_contra hPQ
    have hgN := hinN P hP g hg
    exact hcg (hvan P hP.1 ⟨l6, by simp, hP.2⟩ hPQ g ⟨CharactersWithLocalConditions.Ine_le_Dec P hg, hNkp g hgN⟩ (hNω g hgN))
  intro P P' hP hP' h h'
  exact samePl_trans (key P hP h) (samePl_symm (key P' hP' h'))

end ArtinGaloisProofs.b1_i6lin
