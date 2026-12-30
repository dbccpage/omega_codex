import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.TrivialAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.CrossedHomLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.CrossedDecompositionKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cl_step (hH2 : H2_Cut) (hOne : One_Cut p) {Φ : Type} [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (b : ℕ → Φ → ZMod p) (hP : ProP p Φ)
    (hF : IsFreeProP p (⊤ : Subgroup Φ)) (hT : IsCofinalOpenNormalTower R U) (hFam : Fam R U b) (hFix : Fix R U b) (j : ℕ)
    (B B' : Subgroup Φ) (lam : B →* Multiplicative (ZMod (p ^ 2))) (hZB : U j ≤ B)
    (hs : Function.Surjective lam) (hk : ∀ y : B, (y : Φ) ∈ U j → lam y = 1) (hle : B' ≤ B)
    (hmem : ∀ y : B, (y : Φ) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd)
    (h' : ¬ Ext R B' (cor B' (U j) (b j))) : ¬ Ext R B (cor B (U j) (b j)) := by
  classical
  rintro ⟨χ, c1, c2⟩
  have hR := hT.1
  have hUo := (hT.2.2.2.1 j).2.1
  have hRU := (hT.2.2.2.1 j).2.2.2
  let B2 : Subgroup Φ := lam.ker.map B.subtype
  have m2 : ∀ y : B, (y : Φ) ∈ B2 ↔ (lam y).toAdd = 0 := fun y =>
    ⟨fun ⟨z, hz, e⟩ => by rw [← show z = y from Subtype.ext e]; exact hz, fun h => ⟨y, h, rfl⟩⟩
  have u2 : U j ≤ B2 := fun y hy => (m2 ⟨y, hZB hy⟩).2 (hk _ hy)
  have b2 : B2 ≤ B := fun y ⟨z, _, e⟩ => e ▸ z.2
  have b2' : B2 ≤ B' := fun y hy => (hmem ⟨y, b2 hy⟩).2 (by rw [(m2 ⟨y, b2 hy⟩).1 hy]; exact dvd_zero _)
  have o2 : IsOpen (B2 : Set Φ) := Subgroup.isOpen_mono u2 hUo
  have oB : IsOpen (B : Set Φ) := Subgroup.isOpen_mono hZB hUo
  have := cl_fin B2 (U j) hUo
  have := cl_fin B B2 o2
  have := cl_fin B' B2 o2
  have i2 : Inv R B2 (cor B2 (U j) (b j)) := cl_cor_inv hR (hFam.1 j)
  choose σ hσ using fun a : ZMod (p ^ 2) => hs (Multiplicative.ofAdd a)
  let vec : Φ → ZMod (p ^ 2) → ZMod p := fun r a => cor B2 (U j) (b j) ((σ a : Φ)⁻¹ * r * σ a)
  have dd : ∀ y z : B, (y : Φ)⁻¹ * z ∈ B2 ↔ (lam y).toAdd = (lam z).toAdd := fun y z => by
    rw [show (y : Φ)⁻¹ * z = ((y⁻¹ * z : B) : Φ) from rfl, m2, map_mul, map_inv, toAdd_mul, toAdd_inv,
      neg_add_eq_zero]
  have sB : ∀ r ∈ R, cor B (U j) (b j) r = ∑ a, vec r a := fun r hr => by
    rw [cl_cor_trans hR b2 u2 (hFam.1 j).2 hr, cl_cor_tr hR i2.2 (fun a => (σ a : Φ)) (fun a => (σ a).2)
      ⟨fun a a' h => ?_, fun q => ⟨(lam q.out).toAdd, ?_⟩⟩ hr]
    · have := (dd _ _).1 (cl_mk_eq.1 h)
      rwa [hσ, hσ] at this
    · conv_rhs => rw [← QuotientGroup.out_eq' q]
      exact cl_mk_eq.2 ((dd _ _).2 (by rw [hσ]; rfl))
  have sB' : ∀ r ∈ R, cor B' (U j) (b j) r = cl_fib p (vec r) 0 := fun r hr => by
    have mem : ∀ i : ZMod p, (σ ((p : ZMod (p ^ 2)) * ((i.val : ℕ) : ZMod (p ^ 2)) + 0) : Φ) ∈ B' := fun i =>
      (hmem _).2 (by rw [hσ, add_zero]; exact Dvd.intro _ rfl)
    rw [cl_cor_trans hR b2' u2 (hFam.1 j).2 hr, cl_cor_tr hR i2.2 _ mem ⟨fun a a' h => ?_, fun q => ?_⟩ hr]
    · rfl
    · have := (dd _ _).1 ((cl_mk_eq (A := B') (C := B2) (x := ⟨_, mem a⟩) (y := ⟨_, mem a'⟩)).1 h)
      rw [hσ, hσ, toAdd_ofAdd, toAdd_ofAdd, add_zero, add_zero, ← Nat.cast_mul, ← Nat.cast_mul,
        ZMod.natCast_eq_natCast_iff', pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt a')] at this
      exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos this)
    · obtain ⟨k, hk'⟩ := (hmem ⟨q.out, hle q.out.2⟩).1 q.out.2
      refine ⟨(k.val : ZMod p), ?_⟩
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      refine cl_mk_eq.2 ((dd _ ⟨q.out, hle q.out.2⟩).2 ?_)
      rw [hσ, hk', toAdd_ofAdd, add_zero, ZMod.val_natCast, prime_mul_mod_eq_prime_mul_zmod_sq, ZMod.natCast_zmod_val]
  have lc : IsLocallyConstant lam := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    exact ⟨(fun z : B => (y : Φ)⁻¹ * z) ⁻¹' B2, o2.preimage (by fun_prop), by simp [B2.one_mem],
      fun z hz => ((dd y z).1 hz).symm⟩
  obtain ⟨ph, p1, p2, p3⟩ := cl_lift p (OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF B oB) lam lc (fun y => χ y)
    ((IsLocallyConstant.iff_continuous _).2 c1.1.domRestrict) fun y z => c1.2 _ y.2 _ z.2
  have hRB : R ≤ B := hRU.trans hZB
  obtain ⟨γ, g1, g2⟩ := cl_key p hR hRB lam (fun y hy => hk y (hRU hy)) hle hmem (σ 1) (by rw [hσ]; rfl) vec
    (fun r hr r' hr' => funext fun a => by
      show cor B2 (U j) (b j) _ = cor B2 (U j) (b j) _ + cor B2 (U j) (b j) _
      rw [← i2.1.2 _ (cl_conj_mem hR hr _) _ (cl_conj_mem hR hr' _)]
      congr 1
      group)
    (fun a => i2.1.1.comp (by fun_prop) fun r hr => cl_conj_mem hR hr _)
    (fun y r hr a => by
      have h1 : ((σ a : Φ)⁻¹ * ((y * σ (a - (lam y).toAdd) : B) : Φ)) ∈ B2 :=
        (dd _ _).2 (by rw [map_mul, hσ, hσ, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, add_sub_cancel])
      show cor B2 (U j) (b j) _ = cor B2 (U j) (b j) _
      rw [← i2.2 _ h1 _ (cl_conj_mem hR hr _)]
      congr 1
      rw [Subgroup.coe_mul]
      group)
    ph p1.continuous p2 fun r hr => by rw [← sB r hr, p3, c2 r hr]
  have hO := hOne hH2 Φ R U b B' j hP hF hT hFam hFix (u2.trans b2') h'
  have e1 := cl_dim p hH2 hR hT.2.1 (hRU.trans (u2.trans b2')) hO (t := σ 1)
    (fun y hy => (hmem (σ 1 * ⟨y, hle hy⟩ * (σ 1)⁻¹)).2 (by
      rw [map_mul lam, map_mul lam, map_inv lam, mul_inv_cancel_comm]; exact (hmem ⟨y, hle hy⟩).1 hy))
    ((hmem (σ 1 ^ p)).2 (by rw [map_pow, hσ, toAdd_pow, toAdd_ofAdd, nsmul_one])) g1
  have e2 : Ext R B' fun r => if h : r ∈ B then cl_fib p (ph ⟨r, h⟩) 0 else 0 := by
    refine ⟨_, ⟨?_, fun y hy z hz => ?_⟩, fun _ _ => rfl⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun y : B' => cl_fib p (ph ⟨y, hle y.2⟩) 0) ?_ fun y => by
        simp [Set.domRestrict, hle y.2]
      exact (p1.comp fun v => cl_fib p v 0).continuous.comp (continuous_subtype_val.subtype_mk _)
    · simp only [dif_pos (hle hy), dif_pos (hle hz), dif_pos (hle (B'.mul_mem hy hz))]
      rw [← cl_fib_dvd p (ph ⟨z, hle hz⟩) 0 _ (dvd_neg.2 ((hmem ⟨y, hle hy⟩).1 hy))]
      simp only [cl_fib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ph ⟨y * z, _⟩ _ = _ from p2 ⟨y, hle hy⟩ ⟨z, hle hz⟩ _, sub_eq_add_neg, add_assoc]
  exact h' (cl_ext_congr (fun r hr => by rw [sB' r hr, g2 r hr, dif_pos (hRB hr)]) (cl_ext_add e2 e1))

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
