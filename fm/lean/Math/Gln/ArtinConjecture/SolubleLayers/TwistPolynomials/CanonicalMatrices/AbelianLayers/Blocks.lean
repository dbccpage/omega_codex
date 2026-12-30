import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.ConnectedPolynomials
namespace ArtinSoluble.G.Can.Exp
open Matrix Charts
variable {ι κ σ O K Δ Δ' : Type} [Field K] [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] [CommGroup Δ'] [Fintype Δ']
  [DecidableEq Δ'] {G : Matrix (ι × Δ) (ι × Δ) K}

variable (G) in
def Inv : Prop := ∀ q q' h g g', G (q, h * g) (q', h * g') = G (q, g) (q', g')

variable (G) in
def blk (x : Δ →* Oˣ) : Matrix ι ι K := of fun q q' => ∑ g, G (q, 1) (q', g) * algebraMap O K (x g)

theorem Inv.perm (h : Inv G) (k l : ι × Δ) (e : k.1 = l.1) :
    ∃ δ : Equiv.Perm (ι × Δ), δ k = l ∧ Prod.fst ∘ δ = Prod.fst ∧ G.submatrix δ δ = G :=
  ⟨.prodCongr (.refl _) (.mulLeft (l.2 / k.2)), Prod.ext e (by simp), rfl, funext₂ fun _ _ => h _ _ _ _ _⟩

theorem Inv.blocks [Fintype (Δ →* Oˣ)] [HasEnoughRootsOfUnity O (Monoid.exponent Δ)] (h : Inv G) :
    (∀ t : ι → K, ev (pminor G) (t ∘ Prod.fst) = ∏ x : Δ →* Oˣ, ev (pminor (blk G x)) t) ∧
      G.rank = ∑ x : Δ →* Oˣ, (blk G x).rank :=
  ArtinSoluble.G.blocks (η := fun x : Δ →* Oˣ => (algebraMap O K).toMonoidHom.comp ((Units.coeHom O).comp x))
    (fun _ _ e => MonoidHom.ext fun g => Units.ext (IsFractionRing.injective O K congr($e g)))
    (Fintype.card_congr (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ O).some.toEquiv) h

variable (G) in
def relBlk (f : Δ →* Δ') (x : Δ →* Oˣ) : Matrix (ι × Δ') (ι × Δ') K :=
  of fun k l => ∑ g, if k.2 * f g = l.2 then G (k.1, 1) (l.1, g) * algebraMap O K (x g) else 0

variable {f : Δ →* Δ'} {x : Δ →* Oˣ}

theorem inv_relBlk : Inv (relBlk G f x) := fun q q' h g g' => by simp [relBlk, mul_assoc]

theorem sum_relBlk (k q) (v : Δ' → K) :
    ∑ d, relBlk G f x k (q, d) * v d = ∑ g, G (k.1, 1) (q, g) * algebraMap O K (x g) * v (k.2 * f g) := by
  simp only [relBlk, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem blk_relBlk (y : Δ' →* Oˣ) : blk (relBlk G f x) y = blk G (x * y.comp f) := by
  ext q q'
  simp [blk, sum_relBlk, mul_assoc]

theorem Inv.zero_of_relBlk (h : Inv G) (hf : Function.Surjective f) {t} (ht : ev (pminor (relBlk G f x)) t = 0) :
    ev (pminor G) (t ∘ Prod.map id f) = 0 := by
  rw [ev_pminor, ← exists_mulVec_eq_zero_iff] at ht ⊢
  obtain ⟨v, h0, hv⟩ := ht
  refine ⟨fun k => algebraMap O K (x k.2) * v (k.1, f k.2), fun e => h0 (funext fun ⟨q, d⟩ => ?_), funext fun ⟨q, g⟩ => ?_⟩
  · obtain ⟨g, rfl⟩ := hf d
    simpa using congrFun e (q, g)
  · have h1 := congrFun hv (q, f g)
    have h2 : (G *ᵥ fun k => algebraMap O K (x k.2) * v (k.1, f k.2)) (q, g) =
        algebraMap O K (x g) * (relBlk G f x *ᵥ v) (q, f g) := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, sum_relBlk]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => (Fintype.sum_equiv (.mulLeft g) _ _ fun d => ?_).symm
      rw [← h q q' g]; simp; ring
    simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply] at h1 ⊢
    rw [h2, Function.comp_apply, Prod.map_apply, id]
    linear_combination algebraMap O K (x g) * h1

variable (O) in
class Roots : Prop where
  out (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity O n

attribute [scoped instance] Roots.out

variable [Roots O]

theorem finite_dual : Finite (Δ →* Oˣ) :=
  .of_equiv _ (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ O).some.symm.toEquiv

theorem Inv.coset [IsAlgClosed K] [Nontrivial ι] [Finite σ] (h : Inv G) (hf : Function.Surjective f)
    (hx : Connected (pminor (blk G x))) (once : ∀ y, pminor (blk G y) = pminor (blk G x) → y = x)
    {b : σ → Finset (ι × Δ') → K} (b1 : ∀ s, b s ∅ = 1)
    (hb : ∀ t, ev (pminor G) (t ∘ Prod.map id f) = 0 → ∃ s, ev (b s) t = 0) :
    ∃ s, ∀ t, ev (b s) (t ∘ Prod.fst) = 0 ↔ ∃ y : Δ →* Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (pminor (blk G y)) t = 0 := by
  let _ := @Fintype.ofFinite (Δ' →* Oˣ) finite_dual
  have h1 := ((inv_relBlk (G := G) (f := f) (x := x)).blocks (O := O)).1
  simp only [blk_relBlk] at h1
  have h2 : Connected (pminor (relBlk G f x)) := by
    refine connected_of_simple hx (pminor_empty _) (fun _ => pminor_empty _) (s₀ := 1)
      (fun y => ⟨fun e => MonoidHom.ext (hf.forall.2 fun g => by simpa using congr($(once _ e) g)), by
        rintro rfl; simp⟩) h1 fun k l e => ?_
    obtain ⟨δ, h1, h2, h3⟩ := (inv_relBlk (G := G) (f := f) (x := x)).perm k l e
    refine ⟨δ, h1, h2, fun t => ?_⟩
    rw [ev_pminor, ev_pminor, ← det_submatrix_equiv_self δ (1 + diagonal t * _)]
    congr 1
    ext i j
    simp [one_apply, ← congrFun₂ h3 i j]
  obtain ⟨s, -, hs⟩ := exists_eq_of_zeros h2 (pminor_empty _) b1 (P := fun _ => True)
    fun t ht => by simpa using hb t (h.zero_of_relBlk hf ht)
  refine ⟨s, fun t => ?_⟩
  rw [hs, h1, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨y, _, hy⟩ => ⟨_, fun g (hg : _ = _) => by simp [hg], hy⟩, fun ⟨y, e, hy⟩ =>
    ⟨f.liftOfSurjective hf ⟨y / x, fun g hg => by simp [e g hg]⟩, Finset.mem_univ _, by simpa using hy⟩⟩

end ArtinSoluble.G.Can.Exp
