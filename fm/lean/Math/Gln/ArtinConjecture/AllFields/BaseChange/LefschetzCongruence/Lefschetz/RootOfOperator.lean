import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FullerFixedLoci
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Algebra.WreathIdentities
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Algebra.WittVectors
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
namespace ArtinAllFields.Tr
open CategoryTheory CoversSameClass Subgroup

theorem lefschetzOnFixed_conj {A R : Type} [CommGroup A] [CommRing R] (χ : A →* R) {X : Space A} {u g g' F : Aut X} (h : SemiconjBy u g g')
    (hu : Commute u F) (hg : Commute g F) (hg' : Commute g' F) : lefschetzOnFixed χ g F = lefschetzOnFixed χ g' F := by
  rw [lefschetzOnFixed, lefschetzOnFixed, dif_pos hg, dif_pos hg']
  refine CohIso.lefschetzNumber_eq_of_homotopy (u := (chains χ).map (fixConj h).hom) (fun _ => inferInstance) (.ofEq ?_)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (hom_ext' fun _ x => Subtype.ext (congrArg (· • x.1) hu.eq))

variable {p n : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {X : Space κˣ}

theorem exists_root (hX : FinDim X) (hf : FiniteCoh ((chains (teich p κ)).obj X)) (g t : Aut X) (hg : g ^ p ^ (n + 1) = 1)
    (ht : ∀ i : ℕ, Commute t (g ^ i * t * (g ^ i)⁻¹)) :
    ∃ (Y : Space κˣ) (Γ : Type) (_ : Group Γ) (ρ : Γ →* Aut Y) (F : Aut Y) (L : Lifts p n Γ),
      FinDim Y ∧ FiniteCoh ((chains (teich p κ)).obj Y) ∧ (∀ γ, Commute (ρ γ) F) ∧
      lefschetzOnFixed (teich p κ) (ρ (L.s 0 (.ofAdd 1))) F = lefschetzOnFixed (teich p κ) g ((t * g) ^ p ^ (n + 1)) ∧
      lefschetzOnFixed (teich p κ) (ρ (L.s (p ^ n) (.ofAdd 1))) F =
        WittVector.frobenius (lefschetzOnFixed (teich p κ) (g ^ p) (g * (t * g ^ p) ^ p ^ n)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨gy, ty, hi, ha, u, uy, hu⟩ := wreath_facts (r := p ^ n) (p := p) hg ht
  rw [← pow_succ] at gy ty hi ha uy
  generalize (t * g) ^ p ^ (n + 1) = y at *
  lift g to centralizer {y} using mem_centralizer_singleton_iff.2 gy
  lift t to centralizer {y} using mem_centralizer_singleton_iff.2 ty
  lift u to centralizer {y} using mem_centralizer_singleton_iff.2 uy
  let y' : centralizer {y} := ⟨y, mem_centralizer_singleton_iff.2 rfl⟩
  obtain ⟨Γ, _, ρ, D, F, hD, hF, hc, hm⟩ : ∃ (Γ : Type) (_ : Group Γ) (ρ : Γ →* Aut (power y (p ^ (n + 1)))) (D : centralizer {y} →* Γ)
      (F : Γ), (∀ a, ρ (D a) = diag _ _ a) ∧ ρ F = root _ _ ∧ (∀ γ, Commute F γ) ∧ F ^ p ^ (n + 1) = D y' :=
    ⟨centralizer {root y (p ^ (n + 1))}, inferInstance, Subgroup.subtype _,
      (diag _ _).codRestrict _ fun a => mem_centralizer_singleton_iff.2 (commute_root a), ⟨_, mem_centralizer_singleton_iff.2 rfl⟩,
      fun _ => rfl, rfl, fun γ => Subtype.ext (γ.2 _ rfl), Subtype.ext (root_pow _ _)⟩
  have hρ : ∀ γ, Commute (ρ γ) (root _ _) := fun γ => hF ▸ (hc γ).symm.map ρ
  choose s hs using fun i : ℕ => exists_cycHom (m := p ^ (n + 1)) (g := (F ^ i)⁻¹ * D (t ^ i * g)) (by
    rw [((hc _).pow_left i).inv_left.mul_pow, inv_pow, pow_right_comm, hm, ← map_pow, ← map_pow,
      show (t ^ i * g) ^ p ^ (n + 1) = y' ^ i from Subtype.ext (hi i), inv_mul_cancel])
  have hA : ∀ (k : ℕ) (b : κˣ), b ^ p ^ k = 1 → b = 1 := fun k b h =>
    Units.ext (iterateFrobenius_inj κ p k (by simpa [iterateFrobenius_def] using congrArg Units.val h))
  have e : ∀ k, p ^ k - 1 + 1 = p ^ k := fun k => Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
  have key := fun (h : centralizer {y}) (hh : h.1 ^ p ^ (n + 1) = 1) => lefschetz_fixed_locus_eq (m := p ^ (n + 1)) (q := 1) (a := y' * h)
    faithful_teich faithful_teich (by simp) ((mul_one _).trans (e _)) (pow_one _) hh (hA _) (hf.fix hX hh)
  have key' : ∀ h : centralizer {y}, (root y (p ^ (n + 1)) ^ (p ^ (n + 1) - 1 + 1))⁻¹ * diag _ _ (y' * h) = diag _ _ h := fun h => by
    rw [e, root_pow, map_mul]; exact inv_mul_cancel_left _ _
  simp only [key'] at key
  refine ⟨_, Γ, inferInstance, ρ, root _ _, ⟨F⁻¹ * D t, s, fun i => ?_, fun x => ?_⟩, finDim _ _ hX, ?_, hρ, ?_, ?_⟩
  · simp [hs, (hc _).inv_left.mul_pow, mul_assoc]
  · have : x = .ofAdd 1 ^ x.toAdd.val := by simp [← ofAdd_nsmul]
    rw [this, map_pow, hs, ← (hc _).inv_left.left_comm, mul_assoc F⁻¹]
    refine (hc _).inv_left.mul_left ((hc _).inv_left.symm.mul_right ?_)
    simpa using Commute.map (x := t) (y := g ^ x.toAdd.val * t * (g ^ x.toAdd.val)⁻¹) (Subtype.ext (ht _)) D
  · exact (CohIso.finiteCoh (u := (chains _).map (fixOne (map_one _)).hom) fun _ => inferInstance).1 (key 1 (one_pow _)).1
  · have : lefschetzOnFixed (teich p κ) g.1 (y'.1 * g.1) = lefschetzOnFixed (teich p κ) g.1 y := by
      rw [lefschetzOnFixed, lefschetzOnFixed, dif_pos gy, dif_pos (gy.mul_right (.refl _)), show fixMap (gy.mul_right (.refl _)) = fixMap gy from
        hom_ext' fun m x => Subtype.ext (congrArg (fun z : X.V.obj m => y • z) x.2)]
    simpa [hs, hD, this] using (key g hg).2
  · have hh : (g.1 ^ p) ^ p ^ n = 1 := by rw [← pow_mul, ← pow_succ', hg]
    have hq : ∀ b, teich p κ (b ^ p) = (WittVector.frobeniusEquiv p κ : WittVector p κ →* WittVector p κ).comp (teich p κ) b := fun b => by
      show WittVector.teichmuller p (b.1 ^ p) = WittVector.frobenius (WittVector.teichmuller p b.1)
      ext (_ | i) <;> simp [-map_pow, hp.ne_zero]
    have h₁ := (lefschetz_fixed_locus_eq (m := p ^ (n + 1)) (r := p ^ n - 1) (a := g * (t * g ^ p) ^ p ^ n) faithful_teich
      (fun b hb => by rw [← hq]; exact faithful_teich _ fun h => hb (hA 1 b (by simpa using h))) hq (by rw [e]; rfl) ha hh (hA _)
      ((finiteCoh_twist _).2 (hf.fix hX hh))).2
    have h₂ := lefschetzOnFixed_conj (teich p κ) ((SemiconjBy.mul_right ((hc (D u)).pow_left (p ^ n)).inv_left.symm
      (SemiconjBy.map (a := u) (x := g * (t * g ^ p) ^ p ^ n) (y := t ^ p ^ n * g) (Subtype.ext hu) D)).map ρ) (hρ _) (hρ _) (hρ _)
    rw [e] at h₁
    dsimp only
    rw [hs, ← h₂, map_mul ρ, map_inv, map_pow ρ, hF, hD, h₁]
    push_cast
    unfold lefschetzOnFixed
    split_ifs
    exacts [lefschetzNumber_chains_ringEquiv_comp _ _, (map_zero _).symm]

end ArtinAllFields.Tr
