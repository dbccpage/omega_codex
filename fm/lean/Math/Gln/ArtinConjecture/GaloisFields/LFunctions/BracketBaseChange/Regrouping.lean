import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.PlaceFibres
import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketBaseChange.AbsoluteConvergence
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
open ArtinGalois.ZZ

theorem hasProd_along {α β : Type*} (d : α → β) {f : α → ℂ} {g : β → ℂ}
    (h : ∀ y, HasProd (fun x : {x // d x = y} => f x) (g y)) {a : ℂ} (k : HasProd f a) : HasProd g a :=
  HasProd.sigma ((Equiv.sigmaFiberEquiv d).hasProd_iff.2 k) h

theorem regroup (LW : LocWell) {π π₁ : Form} (hle : π₁.G ≤ π.G) (htc : IsOverTotallyComplexField π) (htc₁ : IsOverTotallyComplexField π₁) {ι : Type} [Fintype ι]
    (ρ : ι → Form) (hρ : ∀ i, (ρ i).G = π.G) {S T : Set QPlace} (hS : IsFinitePlaceSet π.G S)
    (Se : ι → Set QPlace) (hSe : ∀ i, S ⊆ Se i) (hone : ∀ i v, v ∈ Se i → v ∉ S → (ρ i).euler ((ρ i).pl v) = 1)
    (hT : IsFinitePlaceSet π.G T) (R : Finset QPlace) (hRT : ∀ v ∈ R, v ∈ T) (hR : Set.BijOn π.pl R (π.pl '' T))
    (he : ∀ v, ∀ s : Finset QPlace, Set.BijOn π₁.pl s (fib π π₁ v) →
      ∏ i, (ρ i).euler ((ρ i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (X ^ (resDeg π₁.G w / resDeg π.G w)))
    (u : QPlace → ℂ) (hu : ∀ v, u v ≠ 0)
    (hg : ∀ v ∈ R, ∀ s : Finset QPlace, Set.BijOn π₁.pl s (fib π π₁ v) →
      ∃ Z : Set ℂ, Z.Countable ∧ ∀ z ∉ Z, ∏ i, (ρ i).gamma ((ρ i).pl v) z = u v * ∏ w ∈ s, π₁.gamma (π₁.pl w) z)
    (b : ι → ℂ → ℂ) (hb : ∀ i, (ρ i).IsBracket (Se i) T (b i)) :
    π₁.IsBracket S T fun z => (∏ v ∈ R, u v) * ∏ i, b i z := by
  refine ⟨(Differentiable.fun_finsetProd fun i _ => (hb i).1).const_mul _, ?_⟩
  choose σ hσs hσ using fun v => exists_fib (π := π) (π₁ := π₁) hle v
  have htρ : ∀ i, IsOverTotallyComplexField (ρ i) := fun i g hg => htc g (hρ i ▸ hg)
  choose cb hcb using fun i => (hb i).2
  obtain ⟨cm, hcm⟩ := multipliable_euler π₁
  have descentField2 : ∀ v ∈ R, ∃ c : ℝ, ∀ z : ℂ, c < z.re →
      ∏ i, (ρ i).gamma ((ρ i).pl v) z = u v * ∏ w ∈ σ v, π₁.gamma (π₁.pl w) z := fun v hv => by
    obtain ⟨Z, hZ, h⟩ := hg v hv _ (hσ v)
    exact gamma_identity LW Finset.univ (σ v) ρ (fun _ => π₁) _ _ htρ (fun _ => htc₁) (u v) hZ h
  obtain ⟨cg, hcg⟩ := common_bound R descentField2
  obtain ⟨cι, hcι⟩ := common_bound (Finset.univ : Finset ι) (P := fun i z => cb i < z.re) fun i _ => ⟨cb i, fun _ => id⟩
  refine ⟨max (max cm cg) cι, fun s hs => ?_⟩
  have s1 : cm < s.re := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hs
  have s2 : cg < s.re := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hs
  have s3 : cι < s.re := (le_max_right _ _).trans_lt hs
  choose L hL hLb using fun i => hcb i s (hcι s s3 i (Finset.mem_univ i))
  have hF : ∀ i, HasProd (fun x : {x : RamanujanSelberg.Pl π.K // x ∉ π.pl '' S} =>
      (((ρ i).euler (moveEquiv (hρ i) x.1)).eval (((LocalCorrespondence.lf x.1).q : ℂ) ^ (-s)))⁻¹) (L i) := fun i => by
    let j : {x : RamanujanSelberg.Pl (ρ i).K // x ∉ (ρ i).pl '' Se i} → {x : RamanujanSelberg.Pl π.K // x ∉ π.pl '' S} := fun x =>
      ⟨(moveEquiv (hρ i)).symm x.1, fun ⟨v, hv, e⟩ => x.2 ⟨v, hSe i hv, by
        rw [← moveEquiv_place (hρ i), e, Equiv.apply_symm_apply]⟩⟩
    have ji : Function.Injective j := fun a b e => Subtype.ext ((moveEquiv (hρ i)).symm.injective (congrArg Subtype.val e))
    refine (ji.hasProd_iff ?_).1 ((hL i).congr_fun fun x => ?_)
    · rintro ⟨x, hx⟩ hnot
      obtain ⟨v, rfl⟩ := place_surjective₄ π x
      have hv : v ∉ S := fun h => hx ⟨v, h, rfl⟩
      have hm : (ρ i).pl v ∈ (ρ i).pl '' Se i := by_contra fun h => hnot ⟨⟨_, h⟩, Subtype.ext (by
        show (moveEquiv (hρ i)).symm ((ρ i).pl v) = π.pl v
        rw [← moveEquiv_place (hρ i), Equiv.symm_apply_apply])⟩
      obtain ⟨v', hv', e⟩ := hm
      have hv'S : v' ∉ S := fun h => by
        obtain ⟨g, hg, rfl⟩ := (place_eq_iff₂ (ρ i)).1 e
        exact hv (hS.stable g (hρ i ▸ hg) v' h)
      rw [moveEquiv_place (hρ i), ← e, hone i v' hv' hv'S]
      simp
    · obtain ⟨⟨x, hx⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
      obtain ⟨v, rfl⟩ := place_surjective₄ (ρ i) x
      have e : (moveEquiv (hρ i)).symm ((ρ i).pl v) = π.pl v := by rw [← moveEquiv_place (hρ i), Equiv.symm_apply_apply]
      simp only [Function.comp_apply, j, e, moveEquiv_place, residueCard_place₂, hρ i]
  have hprod := hasProd_prod fun i (_ : i ∈ (Finset.univ : Finset ι)) => hF i
  obtain ⟨L₁, hL₁⟩ := hcm s s1 (π₁.pl '' S)
  let d : {y : RamanujanSelberg.Pl π₁.K // y ∉ π₁.pl '' S} → {x : RamanujanSelberg.Pl π.K // x ∉ π.pl '' S} := fun y =>
    ⟨down π π₁ y.1, fun ⟨v, hv, e⟩ => by
      obtain ⟨w, hw, e'⟩ := (down_iff hle).1 e.symm
      obtain ⟨g, hg, rfl⟩ := (place_eq_iff₂ π).1 hw.symm
      exact y.2 ⟨_, hS.stable g hg v hv, e'⟩⟩
  have hpush := hasProd_along d (g := fun x => ∏ i,
      (((ρ i).euler (moveEquiv (hρ i) x.1)).eval (((LocalCorrespondence.lf x.1).q : ℂ) ^ (-s)))⁻¹) ?_ hL₁
  swap
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := place_surjective₄ π x
    have hv : v ∉ S := fun h => hx ⟨v, h, rfl⟩
    let k : {w // w ∈ σ v} → {y : {y : RamanujanSelberg.Pl π₁.K // y ∉ π₁.pl '' S} // d y = ⟨π.pl v, hx⟩} := fun w =>
      ⟨⟨π₁.pl w.1, fun h => hx (hσs v w.1 w.2 ▸ ⟨w.1, (mem_image_place fun g hg => hS.stable g (hle hg)).1 h, rfl⟩)⟩,
        Subtype.ext ((down_place hle w.1).trans (hσs v w.1 w.2))⟩
    have kb : Function.Bijective k := by
      refine ⟨fun a b e => Subtype.ext ((hσ v).injOn a.2 b.2 (congrArg (fun z => z.1.1) e)), fun ⟨⟨y, hy⟩, hd⟩ => ?_⟩
      obtain ⟨w, hw, e⟩ := (hσ v).surjOn ((down_iff hle).1 (congrArg Subtype.val hd))
      exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext e)⟩
    refine (Equiv.ofBijective k kb).hasProd_iff.1 ?_
    convert hasProd_fintype _ using 1
    simp only [moveEquiv_place, Function.comp_apply, Equiv.ofBijective_apply, k, Finset.prod_inv_distrib, ← eval_prod, he v _ (hσ v)]
    rw [eval_prod, ← Finset.prod_coe_sort]
    exact congrArg _ (Finset.prod_congr rfl fun w _ => eval_comp_q hle (hσs v w.1 w.2) _ s)
  have eL : L₁ = ∏ i, L i := hpush.unique hprod
  refine ⟨L₁, hL₁, ?_⟩
  rw [finprod_fibres hle hRT hT.stable hR σ (fun v _ => hσ v)]
  simp only [hLb, Finset.prod_mul_distrib, ← eL, fun i => finprod_bij (bijOn_move (hρ i) hR) (fun x => ((ρ i).gamma x s)⁻¹)]
  rw [Finset.prod_comm (s := (Finset.univ : Finset ι)), mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, hcg s s2 v hv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hu v), one_mul]

end ArtinGaloisProofs.BracketBaseChangeFromLocalFactors
