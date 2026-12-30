import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Chebotarev
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.DualClassPairing
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A Q k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing Q] [Field k] {ρ : MatRep F.G ι Λ} {S T : F.Lev} {g : F.G} {q : F.Prime}

theorem Centre.vanish [CharZero k] [Algebra Λ k] {c : Conds B F ι k} (h : Centre ρ S T g (algebraMap Λ k) c)
    (root : ((ρ g).map (algebraMap Λ k)).charpoly.IsRoot 1) {z} (hz : z ∈ tames T) {u : B.PrimesAboveP F.K} {J : Type} [Fintype J] {m : J → _}
    (hm : ∀ j, m j ∈ ρ.H1 Λ T.set (tames T) k) (li : LinearIndependent k fun j i => (c.glue i).val fun g => m j (z, g • z))
    {d : J → Form u.K.fixingSubgroup ι k} (cyc : ∀ j v, (d j).val (fun g => (cpt ρ u g).map (algebraMap Λ k) *ᵥ v - v) = 0)
    (zero : ∀ q, Adm S T g q → ∃ b ∈ ρ.H1 Λ (T.set ∪ q.place.prime F.G) (tames T) k, (∀ i, (c.glue i).val (fun g => b (z, g • z)) = 0) ∧
      (ρ (frob q)).map (algebraMap Λ k) *ᵥ b (z, tau q • z) = b (z, tau q • z) ∧ ∃ ℓ, ℓ ᵥ* (ρ (frob q)).map (algebraMap Λ k) = ℓ ∧ ℓ ⬝ᵥ b (z, tau q • z) ≠ 0 ∧
      ∑ j, (d j).val (fun s => b (z, B.loc F.K u.emb s • z)) * ℓ ⬝ᵥ m j (z, frob q • z) = 0) (j) :
    Spanned (algebraMap Λ k) (cpt ρ u) (c u) (d j) := by
  have R := h.isRep.base k
  have st (g : F.G) (z) (m : z ∈ tames T) : g • z ∈ tames T := (ChebotarevFrobenius.tames_set T).stable g g.2 z m
  have cm (j) := (ChebotarevFrobenius.mem_H1.1 (hm j)).cocycle st hz
  choose y hy sp val using fun j => ChebotarevFrobenius.exists_dual h.isRep h.ne (fun v => (h.cond v).cycle) h.xi (cyc j)
  obtain ⟨s, ⟨w, hw, sI⟩, a, sc : ρ.base k s = _, sq⟩ := h.scalar
  let N := (ramKer F.G S.set).subgroupOf F.G
  let H := MonoidHom.ker (ρ.base k) ⊓ F.ε.ker ⊓ (T.toCl.toMonoidHom.ker ⊓ N)
  have key (x) (hx : x ∈ H) : ∃ e ≠ 0, ∃ ℓ ≠ 0, ρ.base k g *ᵥ e = e ∧ (ρ.base k g)ᵀ *ᵥ ℓ = ℓ ∧ ∑ j, e ⬝ᵥ y j (x * g) * ℓ ⬝ᵥ m j (z, (x * g) • z) = 0 := by
    obtain ⟨⟨x₁ : ρ.base k x = 1, x₂ : F.ε x = 1⟩, x₃ : T.toCl.toMonoidHom x = 1, x₄⟩ := hx
    have ε : F.ε (x * g) = 1 := by rw [map_mul, x₂, h.eps, one_mul]
    obtain ⟨q, fr, nr⟩ := ChebotarevFrobenius.exists_near T ε
    obtain ⟨b, hb, sat, fe, ℓ, fl, ne, sum⟩ := zero q ⟨fr.deep, fr.notMem, by
      have := nr.isConj T.toCl.toMonoidHom fun n m => (cl_coe n).symm.trans (cl_eq_one_of_mem_ramKer m)
      rwa [isConj_iff_eq, map_mul, x₃, one_mul] at this, fun G _ _ f _ lc un => by
      have k (n : F.G) : ↑n ∈ ramKer F.G S.set → f n = 1 := mem_of_mem_ramKer S.isLevel.stable (H := f.ker) (lc.isClosed_fiber 1) un
      simpa only [map_mul, k x x₄, one_mul] using nr.isConj f fun n m => k n (ramKer_mono le_rfl h.le m)⟩
    replace hb := ChebotarevFrobenius.mem_H1.1 hb
    obtain ⟨l, l0, l₁, l₂⟩ := nr.move R (ℓ := ℓ) (fun e => ne (by simp [e])) fl
    obtain ⟨e, e0, e₁, e₂⟩ := nr.move (R.tate T.isLevel.2) (ℓ := b (z, tau q • z)) (fun e => ne (by simp [e]))
      ((ChebotarevFrobenius.tate_fix (((isFrob_frob q).isDeep_iff fr.deep.not_wild).1 fr.deep)).2 fe)
    rw [ChebotarevFrobenius.tate_fix (g := x * g) ε] at e₁
    rw [map_mul, x₁, one_mul] at l₁ e₁
    refine ⟨e, e0, l, l0, e₁, by rwa [Matrix.mulVec_transpose], ?_⟩
    rw [← neg_eq_zero, ← sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [val j q fr _ (hb.cocycle st hz) (hb.mem_trivialOn st hz) (ChebotarevFrobenius.mem_sat.2 sat), e₂ _ (hy j), l₂ _ (cm j), neg_mul]
  obtain ⟨e, e0, ℓ, l0, fe, fl, -⟩ := key 1 (one_mem _)
  have ab {G : Type} [CommGroup G] (f : F.G →* G) (x) : (x * s)⁻¹ * (s * x) ∈ f.ker := f.eq_iff.1 (by rw [map_mul, map_mul, mul_comm])
  refine sp j (ChebotarevFrobenius.quadratic (H := H) (g := g) (fun x => Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨?_, ab _ x⟩, Subgroup.mem_inf.2 ⟨ab _ x, ?_⟩⟩)
    (fun _ m => m.1.1) sc sq h.irr l0 (fun _ m => m.1.2)
    (Place.eps_eq_one_of_mem_I (fun m => hw (S.isLevel.2 m)) sI) e0 cm hy ?_ (fun x hx => ?_) j)
  · rw [← MonoidHom.eq_iff, map_mul, map_mul, sc, smul_one_mul, mul_smul_one]
  · have m : s ∈ N := I_le_ramKer F.G hw ⟨sI, s.2⟩
    simpa only [mul_inv_rev, mul_assoc] using mul_mem (inv_mem m) (Subgroup.Normal.conj_mem' inferInstance s m x)
  · rintro t ⟨v, e⟩
    refine Fintype.linearIndependent_iff.1 li t (funext fun i => ?_)
    have : Annihilation.lin (c.glue i) (cobd (ρ.base k).lin v) = 0 := (Annihilation.val_push ..).trans ((h.cond i.1).cycle i.2 v)
    simp only [e, map_sum, map_smul] at this
    exact (Finset.sum_apply ..).trans this
  · obtain ⟨e', e0, ℓ', l0, fe', fl', sum⟩ := key x hx
    obtain ⟨t, rfl⟩ := ChebotarevFrobenius.line h.simple e0 fe' fe
    obtain ⟨t', rfl⟩ := ChebotarevFrobenius.line (by rw [Matrix.charpoly_transpose]; exact h.simple) l0 fl' fl
    simp only [smul_dotProduct, smul_mul_smul_comm, ← Finset.smul_sum, sum, smul_zero]

end ArtinAllFields.EF.MC.GreenLemmaOverField
