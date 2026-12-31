import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
noncomputable section
namespace ArtinSoluble.R.Setting
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y : D.Pt X} {x : D.W} {𝓕 : Filter D.Probe}
  {A κ : Type} [CommRing A] [CA.IsCNL A] [CharP A p] [Field κ] [Algebra A κ] {S Z : Set (Place p)} {E : ImagQuad p}
  {P : D.Probe → Prop} {ρ : MatRep D.GK (ZMod p) κ}

theorem Generic.eventually_line (h𝓕 : D.Generic X x 𝓕) (hsim : ∀ᶠ q in 𝓕, D.Simple y q) (hn : D.Near y ρ) :
    ∀ᶠ q in 𝓕, IsLineMat 1 (ρ q.φK) (Pi.single 0 1) 0 0 ∧ ρ q.φK *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  obtain ⟨θ, η, rfl, h1, S, hS, h2⟩ := hn
  filter_upwards [hsim, h𝓕.cl hS] with q hq hc
  rw [MatRep.twist_apply, h2 _ (D.K1_le_Kω q.φ_mem_K1) hc, Units.val_one, one_smul, D.V_K1 θ q.φ_mem_K1, ← diagonal_one]
  refine ⟨.of_diagonal 0 (by simp) (by simp) fun j hj => (sub_ne_zero.2 fun e => hq j hj ?_).isUnit, ?_⟩
  · simpa using h1 (D.ξ j q.φ) 1 (by simpa using e)
  · rw [diagonal_mulVec_single]; simp

theorem Generic.exists_galVec_ne_zero (h𝓕 : D.Generic X x 𝓕) (hy : D.MemOpenSet y) (hsim : ∀ᶠ q in 𝓕, D.Simple y q)
    (hP : ∀ᶠ q in 𝓕, P q) (hn : D.Near y ρ) (hρ : ρ.IsRep A S) (hZ : IsBalanced E D.K S Z)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥) :
    ∃ J : Finset D.Probe, (⊤ : D.Layer).Splits J ∧ (∀ q ∈ J, P q) ∧
      ρ.Lined A E S Z (fun q : J => q.1.toMarked) (fun _ => Pi.single 0 1) ∧
      ρ.galVec A S Z (fun q : J => q.1.toMarked) (fun _ => Pi.single 0 1) (Charts.sel Finset.univ) ≠ 0 := by
  have h𝒞 : ρ.SeesPairs A S {m | ∃ q : D.Probe, P q ∧ q.toMarked = m} (Pi.single 0 1) := by
    intro T hT _ h hh h' hh' n n'
    obtain ⟨q, a, b, c, d, e⟩ := h𝓕.exists (hP.and ((h𝓕.notMem hT.toIsPrimeSet).and ((h𝓕.eventually_line hsim hn).and
      ((h𝓕.detectK hy hn hZ.level.toIsPrimeSet hh fun ⟨v, e⟩ => n ⟨v, congrFun e.symm⟩).and
        (h𝓕.detectK hy (hn.tate A) hZ.level.toIsPrimeSet hh' fun ⟨v, e⟩ => n' ⟨v, congrFun e.symm⟩)))))
    refine ⟨_, ⟨q, a, rfl⟩, q.isDeep, b, ?_⟩
    rw [show inK D.K.toSubgroup q.φ = q.φK from inK_of_mem _]
    exact ⟨c.1, by simpa using d, _, c.2, by simpa using e⟩
  obtain ⟨n, Q, hQ, hL, h0⟩ := h𝒞.exists_galVec_ne_zero D.p_ne_two hZ hρ reg reg'
  choose q hq e using hQ
  obtain rfl : (fun i => (q i).toMarked) = Q := funext e
  have hinj : Function.Injective q := fun i j h => hL.new.inj i j 1 (one_mem _) (by simp [h])
  let f : Fin n ≃ Finset.univ.image q := .ofBijective (fun i => ⟨q i, by simp⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun a => (Finset.mem_image.1 a.2).imp fun _ h => Subtype.ext h.2⟩
  have hf : (fun a : Finset.univ.image q => a.1.toMarked) = (fun i => (q i).toMarked) ∘ f.symm.toEmbedding :=
    funext fun a => congrArg (fun a : Finset.univ.image q => a.1.toMarked) (f.apply_symm_apply a).symm
  refine ⟨Finset.univ.image q, ⟨?_, fun a _ => a.split_of_isAnticyclotomic Layer.isAnticyclotomic_top⟩, by simpa using hq, ?_⟩
  · simp only [Finset.forall_mem_image]
    exact fun i _ j _ ⟨g, hg, h⟩ => congrArg q (hL.new.inj i j g hg h)
  obtain ⟨u, hu⟩ := hL.galVec_comp_embedding f.symm.toEmbedding
  rw [hf]
  exact ⟨hL.comp _, (hu Finset.univ).trans_ne (by rw [Finset.map_univ_equiv]; simpa using h0)⟩

end ArtinSoluble.R.Setting
