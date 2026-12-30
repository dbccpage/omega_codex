import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CocycleCorners.GeneralCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YCorner
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Matrix
open Function (uncurry)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k ι : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {S : F.Lev} {ρ : MatRep F.G ι k}

theorem totallyComplex (F : Fld E) : TotallyComplex F.G := by
  intro g hg
  obtain ⟨c, hc⟩ := F.mu _ hg
  rw [map_mul, map_mul, map_inv, mul_comm (eps p g) _, mul_inv_cancel_right, eps_complexConjugation] at hc
  push_cast at hc
  have h2 := congrArg PadicInt.toZMod hc
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_sub, map_neg, map_one] at h2
  have h3 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h2
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact F.odd ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h3)

theorem map_eps (hp : (p : A) ∈ nonunits A) (g : F.G) : algebraMap A k (Tate.ep A (g : 𝔾 p)) = 1 := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  rw [Tate.ep_eq_map_eps hp ψ]
  have : (eps p g : ℤ_[p]) = 1 + ((eps p g : ℤ_[p]) - 1) := by ring
  obtain ⟨c, hc⟩ := F.mu g g.2
  rw [this, hc, map_add, map_one, map_mul, map_natCast, map_add, map_one, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

theorem ep_smul_eq_self (hp : (p : A) ∈ nonunits A) {w : Place p} (g : Tate.Loc F.G w) (x : k) : Tate.ep A g.1 • x = x := by
  rw [Algebra.smul_def, map_eps hp (⟨g.1, g.2.2⟩ : F.G), one_mul]

theorem tate_eq_dual' (hp : (p : A) ∈ nonunits A) (ρ : MatRep F.G ι k) : ρ.tate A = ρ.dual := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  refine DFunLike.ext _ _ fun g => ?_
  rw [MatRep.tate_apply, epsChar_eq hp ψ]
  obtain ⟨c, hc⟩ := F.mu g g.2
  have : (eps p g : ℤ_[p]) = 1 + p * c := by rw [← hc]; ring
  rw [this]
  simp [MatRep.dual]

theorem prime_mem_iff (w : Place p) : F.prime w ∈ S.primes ↔ w ∈ S.set := by
  rw [S.mem_primes, ← F.mover_smul]
  exact ⟨fun h => by simpa using S.isLevel.stable _ (inv_mem (F.mover_mem w)) _ h, fun h => S.isLevel.stable _ (F.mover_mem w) _ h⟩

theorem inertiaOff_inv {T : Set (Place p)} {g : F.G} (hg : g ∈ inertiaOff F.G T) : g⁻¹ ∈ inertiaOff F.G T :=
  hg.imp fun _ h => ⟨h.1, inv_mem h.2⟩

variable {b c : F.G → ι → k}

theorem row_mul (hc : IsContCocycle A ρ.dual.lin (inertiaOff F.G S.set) c) (g h : F.G) (x : ι → k) :
    c (g * h)⁻¹ ⬝ᵥ x = c h⁻¹ ⬝ᵥ x + c g⁻¹ ⬝ᵥ (ρ h *ᵥ x) := by
  rw [_root_.mul_inv_rev, hc.mul, add_dotProduct, MatRep.lin_apply, show ρ.dual h⁻¹ = (ρ h⁻¹⁻¹)ᵀ from rfl, inv_inv, mulVec_transpose,
    ← dotProduct_mulVec]

theorem isCont_row {f : F.G → ι → k} (hc : IsCont A c) (hf : IsCont A f) : IsCont A fun x : F.G × F.G => c x.1⁻¹ ⬝ᵥ f x.2 :=
  IsCont.sum _ fun i _ => ((hc.apply i).comp (f := fun x : F.G × F.G => x.1⁻¹) (by fun_prop)).mul ((hf.apply i).comp continuous_snd)

theorem cup_eq_row (hp : (p : A) ∈ nonunits A) (hc : IsContCocycle A ρ.dual.lin (inertiaOff F.G S.set) c) {w : Place p}
    {h : F.G → ι → k} (hh : ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → h (a * b) = h a + ρ a *ᵥ h b) (a b : Tate.Loc F.G w) :
    Tate.cup (Tate.loc w h) (Tate.loc w c) a b =
      c (Tate.toK a)⁻¹ ⬝ᵥ h (Tate.toK b) + Tate.d1 A (fun x : Tate.Loc F.G w => -(h (Tate.toK x) ⬝ᵥ c (Tate.toK x))) a b := by
  have e1 : Tate.cup (Tate.loc w h) (Tate.loc w c) a b = (c (Tate.toK a * Tate.toK b) - c (Tate.toK a)) ⬝ᵥ h (Tate.toK a) := by
    simp [Tate.cup, Tate.loc, dotProduct, smul_eq_mul, map_mul]
  simp only [e1, Tate.d1, ep_smul_eq_self hp, map_mul]
  generalize ha : (Tate.toK a : F.G) = x
  generalize hb : (Tate.toK b : F.G) = y
  have hx : ↑x ∈ w.D := ha ▸ a.2.1
  have hy : ↑y ∈ w.D := hb ▸ b.2.1
  rw [hh x y hx hy, hc.mul x y, MatRep.lin_apply]
  have e2 : ρ x *ᵥ h y ⬝ᵥ ρ.dual x *ᵥ c y = h y ⬝ᵥ c y := by
    rw [show ρ.dual x = (ρ x⁻¹)ᵀ from rfl, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, ← map_mul,
      inv_mul_cancel, map_one, one_mulVec, dotProduct_comm]
  have e3 : c x⁻¹ ⬝ᵥ h y + ρ x *ᵥ h y ⬝ᵥ c x = 0 := by
    have h1 := row_mul hc x⁻¹ x (h y)
    rw [inv_inv] at h1
    have c1 : c 1 = 0 := by simpa using hc.mul 1 1
    rw [inv_mul_cancel, inv_one, c1, zero_dotProduct] at h1
    rw [dotProduct_comm (ρ x *ᵥ h y)]
    exact h1.symm
  simp only [add_dotProduct, dotProduct_add, add_sub_cancel_left]
  rw [e2, dotProduct_comm (ρ.dual x *ᵥ c y)]
  linear_combination -e3

variable (hρ : ρ.IsRep A S.set) (hb : b ∈ ρ.cocycles A S.set) (hc : c ∈ ρ.dual.cocycles A S.set)
include hρ hb hc

theorem exists_corner' (hF : F.F1) (hS : S.L1) (h : ∀ v ∈ S.primes, pairAt A b c v = 0) : ∃ e, IsCorner A S b c e := by
  have hp := hρ.p_mem
  replace hb : IsContCocycle A ρ.lin (inertiaOff F.G S.set) b := hb
  replace hc : IsContCocycle A ρ.dual.lin (inertiaOff F.G S.set) c := hc
  let f : F.G → F.G → k := fun g h => c g⁻¹ ⬝ᵥ b h
  have h2 : ∀ g h l, f g h + f (g * h) l = f h l + f g (h * l) := fun g h l => by
    simp only [f, row_mul hc g h, hb.mul h l, MatRep.lin_apply, dotProduct_add]
    abel
  have hcont : IsCont A (uncurry f) := isCont_row hc.cont hb.cont
  obtain ⟨e, he, hu, hm⟩ := exists_cochain hF hS hp f hcont h2
    (fun g h hh => ⟨by simp [f, hb.unr h hh], by simp [f, hc.unr _ (inertiaOff_inv hh)]⟩) fun v hv => by
      let w := v.place
      let fl : Tate.Loc F.G w → Tate.Loc F.G w → k := fun a b => f (Tate.toK a) (Tate.toK b)
      have hfl : Tate.IsTateTwistTwoCocycle A fl := ⟨hp, hcont.comp (f := fun x : Tate.Loc F.G w × Tate.Loc F.G w => (Tate.toK x.1, Tate.toK x.2))
        ((continuous_inclusion inf_le_right).prodMap (continuous_inclusion inf_le_right)),
        fun a b d => by simp only [fl, ep_smul_eq_self hp, map_mul]; rw [add_comm]; exact h2 _ _ _⟩
      have hu : IsCont A fun x : Tate.Loc F.G w => -(b (Tate.toK x) ⬝ᵥ c (Tate.toK x)) :=
        (IsCont.sum _ fun i _ => ((hb.cont.apply i).comp (continuous_inclusion inf_le_right)).mul
          ((hc.cont.apply i).comp (continuous_inclusion inf_le_right))).neg
      have h0 : Tate.localInvariantCoeff A fl = 0 := by
        have e0 := h v hv
        rw [pairAt, Tate.pair, show Tate.cup (Tate.loc w b) (Tate.loc w c) = fun a d => fl a d + _ from
          funext fun a => funext fun d => cup_eq_row hp hc (fun a d _ _ => hb.mul a d) a d,
          hfl.localInvariant_add (Tate.IsTateTwistTwoCocycle.d1 hp hu), Tate.localInvariant_coboundary hp hu, add_zero] at e0
        exact e0
      obtain ⟨u, hu, eu⟩ := hfl.exists_d1 h0
      let j : Dec v → Tate.Loc F.G w := fun x => ⟨x.1.1, x.2, x.1.2⟩
      refine ⟨u ∘ j, hu.comp (by fun_prop), fun g d => ?_⟩
      have := eu (j g) (j d)
      rw [Tate.d1, ep_smul_eq_self hp] at this
      change u (j g * j d) = u (j g) + u (j d) + fl (j g) (j d)
      linear_combination -this
  exact ⟨e, hm, he, hu⟩

theorem sum_pair_lift' {e : F.G → k} (he : IsCorner A S b c e) : ∃ u : ℤˣ, ∀ (Q : Finset F.Prime) (ξ : F.G → k) (b' : F.G → ι → k),
    (∀ w ∈ Q, Fresh w S ∧ (ρ (frob w) - 1).det ≠ 0) → (∀ g h, ξ (g * h) = ξ g + ξ h) → IsCont A ξ →
    (∀ v ∈ S.primes, ∀ g ∈ Dec v, ξ g = 0) → IsLift A ρ b ξ (S.primes ∪ Q : Finset F.Prime) b' →
    ∑ v ∈ S.primes, pairAt A b' c v = u • ∑ w ∈ Q, ξ (tau w) * theta ρ b c e (frob w) := by
  classical
  refine ⟨-1, fun Q ξ b' hQ hadd hξ hξS hl => ?_⟩
  have hp := hρ.p_mem
  replace hb : IsContCocycle A ρ.lin (inertiaOff F.G S.set) b := hb
  replace hc : IsContCocycle A ρ.dual.lin (inertiaOff F.G S.set) c := hc
  let z : F.G → F.G → k := fun g h => c g⁻¹ ⬝ᵥ (b' h - ξ h • b h) - e g * ξ h
  have z2 : ∀ g h l, z g h + z (g * h) l = z h l + z g (h * l) := fun g h l => by
    simp only [z, row_mul hc g h, hl.mul h l, hb.mul h l, hadd h l, he.mul g h, MatRep.lin_apply, dotProduct_add, dotProduct_sub,
      mulVec_add, mulVec_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_add, add_smul]
    ring
  have zc : IsCont A (uncurry z) :=
    (isCont_row (f := fun h i => b' h i - ξ h * b h i) hc.cont (IsCont.pi fun i => (hl.cont.apply i).sub (hξ.mul (hb.cont.apply i)))).sub
      ((he.cont.comp continuous_fst).mul (hξ.comp continuous_snd))
  have zC2 : Tate.IsTateTwistTwoCocycle A z := ⟨hp, zc, fun g h l => by
    rw [Algebra.smul_def, map_eps hp g, one_mul, add_comm]; exact z2 g h l⟩
  let T : Set (Place p) := F.prime ⁻¹' ↑(S.primes ∪ Q)
  have hST : S.set ⊆ T := fun w hw => Finset.mem_union_left Q ((prime_mem_iff w).2 hw)
  have hT : IsLevel F.K T := by
    refine ⟨⟨fun g hg w hw => ?_, ?_⟩, fun w hw => hST (S.isLevel.pPlaces_subset hw)⟩
    · simpa [T, F.prime_smul hg] using hw
    · refine ((S.primes ∪ Q).finite_toSet.image fun v : F.Prime => v.place.char).subset ?_
      rintro n ⟨w, hw, rfl⟩
      refine ⟨_, hw, ?_⟩
      simp [← F.mover_smul]
  have hv : IsReps F.K T fun i : ↥(S.primes ∪ Q) => i.1.place := by
    refine ⟨fun i => ?_, fun w hw => ⟨⟨F.prime w, hw⟩, (F.mover w)⁻¹, inv_mem (F.mover_mem w), ?_⟩, fun i j g hg h => ?_⟩
    · rw [Set.mem_preimage, F.prime_place]
      exact i.2
    · simp [← F.mover_smul]
    · refine Subtype.ext ?_
      rw [← F.prime_place i.1, ← F.prime_place j.1, ← h, F.prime_smul hg]
  have unr : ∀ w ∉ T, Dual.Unram2 w.D w z := by
    intro w hw a d j _ _ hj
    have hjS : j ∈ inertiaOff F.G S.set := ⟨w, fun h => hw (hST h), hj⟩
    have hjT : j ∈ inertiaOff F.G (F.prime ⁻¹' ↑(S.primes ∪ Q)) := ⟨w, hw, hj⟩
    obtain ⟨bj, ξj⟩ := hl.unr j hjT
    constructor
    · simp only [z, row_mul hc a j, hc.unr _ (inertiaOff_inv hjS), hρ.unr j hjS, he.mul a j, he.unr j hjS, hb.unr j hjS,
        zero_dotProduct, one_mulVec, zero_add, dotProduct_zero, add_zero]
    · simp [z, hl.mul d j, hadd d j, bj, ξj, hb.mul d j, hb.unr j hjS, MatRep.lin_apply]
  have main := zC2.sum_localInvariant_eq_zero (totallyComplex F) hT hv unr
  rw [Finset.sum_coe_sort (S.primes ∪ Q) fun v => Tate.localInvariantCoeff A fun a b : Tate.Loc F.G v.place => z (Tate.toK a) (Tate.toK b),
    Finset.sum_union (Finset.disjoint_right.2 fun w hw => (hQ w hw).1.notMem)] at main
  have hS' : ∀ v ∈ S.primes, pairAt A b' c v = Tate.localInvariantCoeff A fun a b : Tate.Loc F.G v.place => z (Tate.toK a) (Tate.toK b) := by
    intro v hv
    let w := v.place
    have hξ0 : ∀ x : F.G, ↑x ∈ w.D → ξ x = 0 := fun x hx => hξS v hv x hx
    have hm : ∀ a d : F.G, ↑a ∈ w.D → ↑d ∈ w.D → b' (a * d) = b' a + ρ a *ᵥ b' d := fun a d ha _ => by
      rw [hl.mul, hξ0 a ha, zero_smul, add_zero]
    have hu : IsCont A fun x : Tate.Loc F.G w => -(b' (Tate.toK x) ⬝ᵥ c (Tate.toK x)) :=
      (IsCont.sum _ fun i _ => ((hl.cont.apply i).comp (continuous_inclusion inf_le_right)).mul
        ((hc.cont.apply i).comp (continuous_inclusion inf_le_right))).neg
    have hz : ∀ a d : Tate.Loc F.G w, c (Tate.toK a)⁻¹ ⬝ᵥ b' (Tate.toK d) = z (Tate.toK a) (Tate.toK d) := fun a d => by
      simp [z, hξ0 (Tate.toK d) d.2.1]
    rw [pairAt, Tate.pair, show Tate.cup (Tate.loc w b') (Tate.loc w c) = fun a d => z (Tate.toK a) (Tate.toK d) + _ from
      funext fun a => funext fun d => (cup_eq_row hp hc hm a d).trans (by rw [hz]),
      (zC2.res (L := w.D ⊓ F.G) inf_le_right).localInvariant_add (Tate.IsTateTwistTwoCocycle.d1 hp hu), Tate.localInvariant_coboundary hp hu, add_zero]
  have hQ' : ∀ v ∈ Q, (Tate.localInvariantCoeff A fun a b : Tate.Loc F.G v.place => z (Tate.toK a) (Tate.toK b)) =
      ξ (tau v) * theta ρ b c e (frob v) := by
    intro v hv
    obtain ⟨⟨hn, hd, hsplit⟩, hdet⟩ := hQ v hv
    let w := v.place
    obtain ⟨hτ, htame⟩ := isTau_tau hd.not_wild
    have hI : w.I ≤ F.G := w.I_le_D.trans hsplit
    have hφ : ↑(frob v) ∈ w.D := frob_mem v
    have hτD : ↑(tau v) ∈ w.D := w.I_le_D hτ.1.1
    obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
    have key := (zC2.res (L := w.D ⊓ F.G) inf_le_right).localInvariantCoeff_of_isDeep (τ := ⟨tau v, hτD, (tau v).2⟩) (φ := ⟨frob v, hφ, (frob v).2⟩)
      hd.marked hI ψ
    rw [htame hI, map_one, one_smul] at key
    refine key.trans ?_
    change z (tau v) (frob v) - z (frob v) (tau v) = _
    have hτS : tau v ∈ inertiaOff F.G S.set := by
      refine ⟨w, fun h => hn ?_, hτ.1.1⟩
      rw [← F.prime_place v]
      exact (prime_mem_iff w).2 h
    have hbτ := hb.unr _ hτS
    have hcτ := hc.unr _ (inertiaOff_inv hτS)
    have hρτ := hρ.unr _ hτS
    have hcomm : tau v * frob v = frob v * tau v :=
      Subtype.ext (Place.IsDeep.commute hd ⟨hτD, (tau v).2⟩ ⟨hφ, (frob v).2⟩)
    have h1 := hl.mul (tau v) (frob v)
    rw [hcomm, hl.mul (frob v) (tau v), hρτ, hbτ, smul_zero, add_zero, one_mulVec] at h1
    have h2 : (ρ (frob v) - 1) *ᵥ b' (tau v) = ξ (tau v) • b (frob v) := by
      rw [sub_mulVec, one_mulVec]
      linear_combination (norm := abel) h1
    have hb' : b' (tau v) = ξ (tau v) • ((ρ (frob v) - 1)⁻¹ *ᵥ b (frob v)) := by
      rw [← mulVec_smul, ← h2, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    simp only [z, theta, hcτ, zero_dotProduct, he.unr _ hτS, hbτ, hb', smul_zero, sub_zero, dotProduct_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hQ', ← Finset.sum_congr rfl hS'] at main
  rw [Units.smul_def]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  linear_combination main

end ArtinAllFieldsProofs.YCorner
