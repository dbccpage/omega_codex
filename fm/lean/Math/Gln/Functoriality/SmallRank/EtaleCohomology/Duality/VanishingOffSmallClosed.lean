import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.VanishingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.VanishingRanges
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ClosedRestrictionStalkBound
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem isLE_res {T : Set Y} {P Q : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 Q P} (h : IsRes T ρ) (m : ℤ)
    (hm : ∀ x : GPt Y, x.pt ∈ T → ((derivedEtalePullback Λ x.x).obj P).IsLE m) : Q.IsLE m := by
  refine isLE_of_small Q m fun x _ => ?_
  by_cases hx : x.pt ∈ T
  · obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x P).bij (𝟙 _) x.x (Category.id_comp _) 0 0 (add_zero 0) _).2
      ((DerivedArrowOver.cartesianArrow x.x Q).comp ρ x.x 0)
    have h2 : (α.comp (DerivedArrowOver.cartesianArrow x.x P) x.x 0).IsCartesianOfDegree := by
      have h3 : α.comp (DerivedArrowOver.cartesianArrow x.x P) x.x 0 = (DerivedArrowOver.cartesianArrow x.x Q).comp ρ x.x 0 := hα
      rw [h3]; exact h.2 x hx
    have hc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 (DerivedArrowOver.cart_isCartesianOfDegree x.x P)
    have := hm x hx
    exact EtaleCohomologyTheory.IsCartesianOfDegree.isLE hc m m (by simp)
  · exact (DerivedCategory.TStructure.t).isLE_of_isZero (h.1 x hx) m
end ClosedRestrictionStalkBound
open ClosedRestrictionStalkBound
variable (Λ : Type) [Field Λ] {l k : ℕ}
theorem stU [Coef Λ l k] : StU Λ l := by
  intro κ _ _ hl X U f hf j _ n _ T hT t m htr hlt P hP hm τ V v _ hv hτ
  have hprop : IsProper f := hf.isProper
  have hPBC : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj (n := l ^ k) (R := κ) (by
    rw [isUnit_iff_ne_zero]; push_cast; exact pow_ne_zero _ hl) hf
  obtain ⟨a, b, hga, hlb⟩ := hP
  obtain ⟨J, Q, R, hs, hr, hge, hle⟩ := exists_res_tri hT P
  have h0 : τ.comp R.a (𝟙 U) 0 = 0 := by
    have hvJ : VanOn J (Set.range v)ᶜ := by rw [hv, compl_compl]; exact hs.1
    apply (key_bij_3g v J hvJ (DerivedArrowOver.u v) (DerivedArrowOver.cst_isCartesianOfDegree _) 0).1
    change (DerivedArrowOver.u v).comp (τ.comp R.a (𝟙 U) 0) v 0 = (DerivedArrowOver.u v).comp 0 v 0
    rw [DerivedArrowOver.comp_zero, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u v) τ R.a (Category.comp_id v) (Category.comp_id _)
      (Category.comp_id v) (add_zero 0) (add_zero 0) (add_zero 0), hτ, DerivedArrowOver.zero_comp]
  obtain ⟨σ, rfl⟩ := R.hom_pullback_exact_two (𝟙 U) 0 _ τ h0
  have hQa : Q.IsGE a := (hge a hga).2
  have hQb : Q.IsLE m := isLE_res hr m hm
  obtain ⟨B, ε, hε, hBa, hBb⟩ := exists_isExt0 j Q
  have hBa' := hBa a hQa
  have hBb' := hBb m hQb
  obtain ⟨I, e, he, -, -⟩ := exists_isExt0 j (done Λ U)
  obtain ⟨tr, htr'⟩ := poincare_open (d := n) hl j f hPBC he
  obtain ⟨c, hc, -⟩ := existsUnique_cartesian_comp_eq_of_ext0 hε e he.1 0 σ
  have hvB : VanOn B (closure (j '' T))ᶜ := by
    intro x hx
    refine vanOn_image_union_compl_of_isExt0 hε hr.1 x ?_
    by_cases hxj : x.pt ∈ Set.range j
    · obtain ⟨u, hu⟩ := hxj
      refine Or.inl ⟨u, fun huT => hx ?_, hu⟩
      exact subset_closure ⟨u, huT, hu⟩
    · exact Or.inr hxj
  have hvB2 : VanOn B (Set.range j)ᶜ := hε.2
  have hsub := cohomology_vanishing_of_trdeg_le hl hPBC isClosed_closure (trCl f j hT t htr) B a m hvB (2 * n) hlt
  have hc0 : c = 0 := by
    apply (htr' B a m hvB2 (2 * n) 0 (by simp)).1
    refine LinearMap.ext fun w => ?_
    rw [Subsingleton.elim w 0]; simp
  have hσ : σ = 0 := by
    apply (hε.1.bij (𝟙 U) j (Category.id_comp j) 0 0 (add_zero 0) (done Λ U)).1
    change σ.comp ε j 0 = (0 : DerivedArrowOver (𝟙 U) 0 (done Λ U) Q).comp ε j 0
    rw [DerivedArrowOver.zero_comp, ← hc, hc0, DerivedArrowOver.comp_zero]
  rw [hσ, DerivedArrowOver.zero_comp]
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FinitePushforwardColimits
variable {Λ : Type} [CommRing Λ] {U X : SmallScheme₂}

theorem res_bij {j : U ⟶ X} [IsOpenImmersion j] {ω J : D Λ X} {ω' J' : D Λ U}
    (c : DerivedArrowOver j 0 ω' ω) (hc : c.IsCartesianOfDegree) (e : DerivedArrowOver j 0 J' J) (he : e.IsCartesianOfDegree) (d : ℤ)
    (v : DerivedArrowOver (𝟙 X) d ω J) (v' : DerivedArrowOver (𝟙 U) d ω' J') (hv : v'.comp e j d = c.comp v j d)
    {B' : D Λ U} {B : D Λ X} (b : DerivedArrowOver j 0 B' B) (hb : b.IsExt0) (m k : ℤ) (hk : d + m = k)
    (H : Function.Bijective fun a : DerivedArrowOver (𝟙 X) m J B => v.comp a (𝟙 X) k) :
    Function.Bijective fun u : DerivedArrowOver (𝟙 U) m J' B' => v'.comp u (𝟙 U) k := by
  have sq : IsPullback j (𝟙 U) (𝟙 X) j := IsPullback.of_vert_isIso ⟨by simp⟩
  have hP := DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 hb sq e he m j (by simp)
  have hR := DerivedArrowOver.IsExt0.bijective_cartesian_comp_of_ext0 hb sq c hc k j (by simp)
  have hQ := DerivedArrowOver.IsCartesianOfDegree.bij hb.1 (𝟙 U) j (by simp) m m (add_zero m) J'
  have hS := DerivedArrowOver.IsCartesianOfDegree.bij hb.1 (𝟙 U) j (by simp) k k (add_zero k) ω'
  let eP := Equiv.ofBijective _ hP
  let eR := Equiv.ofBijective _ hR
  let eQ := Equiv.ofBijective _ hQ
  let eS := Equiv.ofBijective _ hS
  have key : ∀ u : DerivedArrowOver (𝟙 U) m J' B',
      v'.comp u (𝟙 U) k = eS.symm (eR (v.comp (eP.symm (eQ u)) (𝟙 X) k)) := by
    intro u
    apply eS.injective
    rw [Equiv.apply_symm_apply]
    have h1 : e.comp (eP.symm (eQ u)) j m = u.comp b j m := by
      have := eP.apply_symm_apply (eQ u)
      exact this
    change (v'.comp u (𝟙 U) k).comp b j k = c.comp (v.comp (eP.symm (eQ u)) (𝟙 X) k) j k
    rw [DerivedArrowOver.comp_assoc v' u b (ef := 𝟙 U) (fg := j) (efg := j) (a := k) (b := m) (c := k) (by simp) (by simp) (by simp)
      hk (add_zero m) (by omega), ← h1,
      ← DerivedArrowOver.comp_assoc v' e (eP.symm (eQ u)) (ef := j) (fg := j) (efg := j) (a := d) (b := m) (c := k) (by simp) (by simp)
        (by simp) (add_zero d) (zero_add m) hk,
      hv, DerivedArrowOver.comp_assoc c v (eP.symm (eQ u)) (ef := j) (fg := 𝟙 X) (efg := j) (a := d) (b := k) (c := k) (by simp) (by simp)
        (by simp) (zero_add d) hk hk]
  have : (fun u : DerivedArrowOver (𝟙 U) m J' B' => v'.comp u (𝟙 U) k) =
      eS.symm ∘ eR ∘ (fun a : DerivedArrowOver (𝟙 X) m J B => v.comp a (𝟙 X) k) ∘ eP.symm ∘ eQ := funext key
  rw [this]
  exact eS.symm.bijective.comp (eR.bijective.comp (H.comp (eP.symm.bijective.comp eQ.bijective)))

end FinitePushforwardColimits

theorem stPure (Λ : Type) [Field Λ] (l k : ℕ) [hC : Coef Λ l k] : StPure Λ l := by
  intro T κ _ _ hl X f hf z U j _ n _
  have hlk : IsUnit (((l ^ k : ℕ)) : κ) := by
    rw [Nat.cast_pow]; exact (isUnit_iff_ne_zero.2 hl).pow k
  have hP : UniversalPushforwardBaseChange Λ f := properBaseChange_of_isProj hlk hf
  have : IsProper f := hf.isProper
  obtain ⟨J, e, he, -, -⟩ := exists_isExt0 (Λ := Λ) j (done Λ U)
  obtain ⟨hJ0, hJ1⟩ := isGE_and_isLE_of_isExt0 he
  obtain ⟨t', ht'⟩ := poincare_open hl j f hP (d := n) he
  have vac : ∀ B : D Λ X, VanOn B (Set.univ : Set X)ᶜ := fun B x hx => absurd (Set.mem_univ _) hx
  obtain ⟨v, hv⟩ := (z.perf J 0 0 (vac J) (2 * n) (-(2 * n)) (by ring)).2 t'
  have H : ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b], VanOn B (Set.range j)ᶜ → ∀ (m k' : ℤ) (hk : -(2 * (n : ℤ)) + m = k'),
      Function.Bijective fun u : DerivedArrowOver (𝟙 X) m J B => v.comp u (𝟙 X) k' := by
    intro B a b _ _ hB m k' hk
    have b1 := ht' B a b hB (2 * n - m) m (by ring)
    have b2 := z.perf B a b (vac B) (2 * n - m) k' (by omega)
    refine (Function.Bijective.of_comp_iff' b2 _).1 ?_
    convert b1 using 1
    funext u
    apply LinearMap.ext
    intro c
    have h3 := DerivedArrowOver.act_act (ef := 𝟙 X) v u c (a := 2 * n) (b := 0) (d := k') (by simp) (by ring) (by ring) hk
    have h4 := LinearMap.congr_fun hv (u.act c (2 * n) (by ring))
    simp only [LinearMap.comp_apply] at h4 ⊢
    change z.t ((v.comp u (𝟙 X) k').act c 0 _) = t' (u.act c (2 * n) _)
    rw [← h3]
    exact h4
  obtain ⟨v', hv'⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij he.1 (𝟙 U) j (by simp) (-(2 * (n : ℤ))) _ (add_zero _) ((derivedEtalePullback Λ j).obj z.ω)).2
    ((DerivedArrowOver.cartesianArrow j z.ω).comp v j (-(2 * (n : ℤ))))
  have hc := DerivedArrowOver.cart_isCartesianOfDegree (Λ := Λ) j z.ω
  have H' : ∀ (B' : D Λ U) (a b : ℤ) [B'.IsGE a] [B'.IsLE b] (m k' : ℤ) (hk : -(2 * (n : ℤ)) + m = k'),
      Function.Bijective fun u : DerivedArrowOver (𝟙 U) m (done Λ U) B' => v'.comp u (𝟙 U) k' := by
    intro B' a b _ _ m k' hk
    obtain ⟨B, β, hβ, hg, hle⟩ := exists_isExt0 (Λ := Λ) j B'
    have := hg a inferInstance
    have := hle b inferInstance
    exact FinitePushforwardColimits.res_bij _ hc e he.1 _ v v' hv' β hβ m k' hk (H B a b hβ.2 m k' hk)
  obtain ⟨a, b, ha, hb⟩ := z.cons.1
  have haL : ((derivedEtalePullback Λ j).obj z.ω).IsGE a := IsCartesianOfDegree.isGE hc a a (add_zero a)
  have hbL : ((derivedEtalePullback Λ j).obj z.ω).IsLE b := IsCartesianOfDegree.isLE hc b b (add_zero b)
  obtain ⟨u₀, hu₀⟩ := (H' ((derivedEtalePullback Λ j).obj z.ω) a b (2 * n) 0 (by ring)).2 (DerivedArrowOver.id _)
  replace hu₀ : v'.comp u₀ (𝟙 U) 0 (by simp) (by ring) = DerivedArrowOver.id _ := hu₀
  have hu₀' : u₀.comp v' (𝟙 U) 0 (by simp) (by ring) = DerivedArrowOver.id (done Λ U) := by
    apply (H' (done Λ U) 0 0 0 (-(2 * (n : ℤ))) (by ring)).1
    change v'.comp (u₀.comp v' (𝟙 U) 0 (by simp) (by ring)) (𝟙 U) _ = v'.comp (DerivedArrowOver.id _) (𝟙 U) _
    rw [← DerivedArrowOver.comp_assoc v' u₀ v' (ef := 𝟙 U) (fg := 𝟙 U) (efg := 𝟙 U) (a := 0) (b := 0) (by simp) (by simp) (by simp)
      (by ring) (by ring) (by ring), hu₀, DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have hcu : u₀.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_bij u₀ fun m k' hk M => ?_
    refine Function.bijective_iff_has_inverse.2 ⟨fun y => y.comp v' (𝟙 U) m (by simp) (by omega), fun x => ?_, fun y => ?_⟩
    · change (x.comp u₀ (𝟙 U) k').comp v' (𝟙 U) m = x
      rw [DerivedArrowOver.comp_assoc x u₀ v' (ef := 𝟙 U) (fg := 𝟙 U) (efg := 𝟙 U) (a := k') (b := 0) (by simp) (by simp) (by simp)
        hk (by ring) (by omega), hu₀', DerivedArrowOver.comp_id]
    · change (y.comp v' (𝟙 U) m).comp u₀ (𝟙 U) k' = y
      rw [DerivedArrowOver.comp_assoc y v' u₀ (ef := 𝟙 U) (fg := 𝟙 U) (efg := 𝟙 U) (a := m) (b := 0) (by simp) (by simp) (by simp)
        (by omega) (by ring) hk, hu₀, DerivedArrowOver.comp_id]
  exact ⟨u₀.comp (DerivedArrowOver.cartesianArrow j z.ω) j (2 * n) (by simp) (by ring), hcu.comp hc _ _⟩
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace VanishingOffClosed
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂} {l k : ℕ}

structure Adj {A : SmallScheme₂} (f : A ⟶ S) (B : D Λ A) (L : D Λ S) where
  E : D Λ A
  ω : DerivedArrowOver f 0 E L
  η : DerivedArrowOver (𝟙 A) 2 E B
  cω : ω.IsCartesianOfDegree
  surj : ∀ ⦃M : D Λ S⦄, Bdd M → ∀ ⦃K : D Λ A⦄ (χ : DerivedArrowOver f 0 K M), χ.IsCartesianOfDegree → ∀ (m : ℤ) (v : DerivedArrowOver (𝟙 A) (m + 2) K B),
    ∃ (a : DerivedArrowOver (𝟙 S) m M L) (V : DerivedArrowOver (𝟙 A) m K E), toSchemeWithComplexHom V ≫ toSchemeWithComplexHom ω = toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a ∧ toSchemeWithComplexHom V ≫ toSchemeWithComplexHom η = toSchemeWithComplexHom v
  inj : ∀ ⦃M : D Λ S⦄, Bdd M → ∀ ⦃K : D Λ A⦄ (χ : DerivedArrowOver f 0 K M), χ.IsCartesianOfDegree → ∀ (m : ℤ) (a a' : DerivedArrowOver (𝟙 S) m M L)
    (V V' : DerivedArrowOver (𝟙 A) m K E), toSchemeWithComplexHom V ≫ toSchemeWithComplexHom ω = toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a → toSchemeWithComplexHom V' ≫ toSchemeWithComplexHom ω = toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a' →
    toSchemeWithComplexHom V ≫ toSchemeWithComplexHom η = toSchemeWithComplexHom V' ≫ toSchemeWithComplexHom η → a = a'

theorem Adj.cpt {Λ : Type} [Field Λ] {A : SmallScheme₂} {f : A ⟶ S} {B : D Λ A} {L : D Λ S} (z : Adj f B L) (hB : Cpt B) :
    Cpt L := by
  intro J _ _ F c hc n
  obtain ⟨H₁, H₂⟩ := hB J (F ⋙ pb Λ f) ((pb Λ f).mapCocone c) (isColimitOfPreserves (pb Λ f) hc) (n + 2)
  have cc : ∀ G : Sh Λ S, (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))).IsCartesianOfDegree := fun G => (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance
  have nt : ∀ {G G' : Sh Λ S} (b : G ⟶ G'), toSchemeWithComplexHom (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ A).map ((pb Λ f).map b))) ≫
      toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))) = toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G'))) ≫ toSchemeWithComplexHom (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ S).map b)) :=
    fun b => by have := ofSh_id_comp_naturality f b; rwa [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at this
  have lift : ∀ (G : Sh Λ S) (x : DerivedArrowOver (𝟙 S) n ((singleTerm₂ Λ S).obj G) L), ∃ V : DerivedArrowOver (𝟙 A) n ((singleTerm₂ Λ A).obj ((pb Λ f).obj G)) z.E,
      toSchemeWithComplexHom V ≫ toSchemeWithComplexHom z.ω = toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))) ≫ toSchemeWithComplexHom x := fun G x => by
    obtain ⟨V, hV⟩ := z.cω.exists_comp_toSchemeWithComplexHom_eq (𝟙 A) n ((DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))).comp x f n) (Category.id_comp _) (add_zero n)
    exact ⟨V, by rw [hV, toSchemeWithComplexHom_comp]⟩
  have mv : ∀ {G G' : Sh Λ S} (b : G ⟶ G') (x : DerivedArrowOver (𝟙 S) n ((singleTerm₂ Λ S).obj G) L)
      (V : DerivedArrowOver (𝟙 A) n ((singleTerm₂ Λ A).obj ((pb Λ f).obj G)) z.E),
      toSchemeWithComplexHom V ≫ toSchemeWithComplexHom z.ω = toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))) ≫ toSchemeWithComplexHom x →
      toSchemeWithComplexHom ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ A).map ((pb Λ f).map b))).comp V (𝟙 A) n) ≫ toSchemeWithComplexHom z.ω =
        toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G'))) ≫ toSchemeWithComplexHom ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ S).map b)).comp x (𝟙 S) n) := fun b x V h => by
    rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, h, reassoc_of% nt b]
  have z0 : ∀ G : Sh Λ S, toSchemeWithComplexHom (0 : DerivedArrowOver (𝟙 A) n ((singleTerm₂ Λ A).obj ((pb Λ f).obj G)) z.E) ≫ toSchemeWithComplexHom z.ω =
      toSchemeWithComplexHom (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj G))) ≫ toSchemeWithComplexHom (0 : DerivedArrowOver (𝟙 S) n ((singleTerm₂ Λ S).obj G) L) := fun G => by
    rw [← toSchemeWithComplexHom_comp _ _ (Category.id_comp f) (add_zero n), ← toSchemeWithComplexHom_comp _ _ (Category.comp_id f) (zero_add n),
      DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]
  have z1 : ∀ G : Sh Λ S, toSchemeWithComplexHom (0 : DerivedArrowOver (𝟙 A) n ((singleTerm₂ Λ A).obj ((pb Λ f).obj G)) z.E) ≫ toSchemeWithComplexHom z.η =
      toSchemeWithComplexHom (0 : DerivedArrowOver (𝟙 A) (n + 2) ((singleTerm₂ Λ A).obj ((pb Λ f).obj G)) B) := fun G => by
    rw [← toSchemeWithComplexHom_comp _ _ (Category.id_comp _) rfl, DerivedArrowOver.zero_comp]
  refine ⟨fun x => ?_, fun j y hy => ?_⟩
  · obtain ⟨V, hV⟩ := lift _ x
    obtain ⟨j, y, hy⟩ := H₁ (V.comp z.η (𝟙 A) (n + 2))
    obtain ⟨a, W, h₁, h₂⟩ := z.surj (bounded_single₂ _) _ (cc (F.obj j)) n y
    refine ⟨j, a, z.inj (bounded_single₂ _) _ (cc c.pt) n _ _ _ _ (mv (c.ι.app j) a W h₁) hV ?_⟩
    have hy' : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ A).map ((pb Λ f).map (c.ι.app j)))).comp y (𝟙 A) (n + 2) =
      V.comp z.η (𝟙 A) (n + 2) := hy
    rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at hy'
    rw [toSchemeWithComplexHom_comp, Category.assoc, h₂, hy']
  · obtain ⟨V, hV⟩ := lift _ y
    have h₁ := mv (c.ι.app j) y V hV
    rw [hy, ← z0] at h₁
    have h₂ := z.cω.shiftedHom_cancel h₁
    obtain ⟨i, a, ha⟩ := H₂ j (V.comp z.η (𝟙 A) (n + 2)) (by
      show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ A).map ((pb Λ f).map (c.ι.app j)))).comp (V.comp z.η (𝟙 A) (n + 2)) (𝟙 A) (n + 2) = 0
      rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, ← Category.assoc, ← toSchemeWithComplexHom_comp _ _ (Category.id_comp _) (zero_add n), h₂]
      exact z1 _)
    refine ⟨i, a, z.inj (bounded_single₂ _) _ (cc (F.obj i)) n _ _ _ _ (mv (F.map a) y V hV) (z0 _) ?_⟩
    have ha' : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ A).map ((pb Λ f).map (F.map a)))).comp (V.comp z.η (𝟙 A) (n + 2)) (𝟙 A) (n + 2) = 0 := ha
    rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at ha'
    rw [toSchemeWithComplexHom_comp, Category.assoc, ha', z1]

theorem exists_inf (Q : P1 S) : ∃ i : S ⟶ Q.P, i ≫ Q.p = 𝟙 S ∧ Set.range i = (Set.range Q.j)ᶜ := by
  obtain ⟨σ, h₁, -, h₂⟩ := exists_section_sectionZeroSet_eq_range₂ Q.a1' 0
  have h₃ : SectionZeroSet Q.t' = Set.range σ := by rw [← h₂]; simp [fn]
  refine ⟨σ ≫ Q.j', by rw [Category.assoc, h₁], Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨s, rfl⟩ hs
    have : σ s ∈ SectionZeroSet Q.t' := h₃ ▸ ⟨s, rfl⟩
    exact this ((Q.ov' (σ s)).1 hs)
  · obtain ⟨y, rfl⟩ := (Q.cov x).resolve_left hx
    have : y ∈ SectionZeroSet Q.t' := fun h => hx ((Q.ov' y).2 h)
    obtain ⟨s, rfl⟩ := h₃ ▸ this
    exact ⟨s, rfl⟩

variable [hΛ : Coef Λ l k]
include hΛ
theorem adj [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {B : D Λ Q.A} (hB : Bdd B) (y : ShriekPushforward Q B) :
    Nonempty (Adj (Q.j ≫ Q.p) B y.L) := by
  have := Q.isQuasiCompactSeparated_affineLine; have := Q.isQuasiCompactSeparated_projLine
  have hI : EtaleCohomologyTheory.Inv (l ^ k) S := hζ.isUnit_prime_pow_of_prim hΛ.pr hΛ.pos
  obtain ⟨R, -, dR, -, -, tR⟩ := exists_projLineCartesianSquare_of_isPullback Q (IsPullback.of_hasPullback Q.p Q.p)
  obtain ⟨Q₁, -, d₀, -, -, t₀⟩ := exists_projLineCartesianSquare_of_isPullback R (IsPullback.of_hasPullback R.p Q.j)
  obtain ⟨d, ha⟩ : ∃ d : ProjLineCartesianSquare Q₁ Q (Q.j ≫ Q.p), d.a = d₀.a ≫ dR.a := ⟨d₀.comp dR, rfl⟩
  have ht : fn d.a Q.t = Q₁.t := by rw [ha, fn_comp_eq_fn_fn₂, tR, t₀]
  obtain ⟨Δ, h₁, hΔ, hu⟩ := exists_section_sectionZeroSet_eq_range₂ Q₁.a1 Q.t
  have h₂ : Δ ≫ d.a = 𝟙 _ := Q.a1.hom_ext_of_isA1 (by rw [Category.assoc, d.wA, ← Category.assoc, h₁])
    (by rw [fn_comp_eq_fn_fn₂, ht, hΔ, fn_id_eq_self])
  have hbc : BCAlong Λ Q.p (Q.j ≫ Q.p) := (properBaseChange_projLine hI Q).baseChangeAlong_of_properBaseChange _
  obtain ⟨η⟩ := ShriekUnitData.nonempty (hζ := (hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) hbc h₁ h₂ hu hB y
  have bL := bdd_shriekPushforward y hB
  have bE := η.cω.bdd bL
  obtain ⟨z⟩ := nonempty_shriekPushforward_of_bdd Q bE
  obtain ⟨θ, hθ⟩ := z.exists_map y η.β.b
  have cθ := isCartesianOfDegree_shriek_eta hζ d₀ dR (properBaseChange_projLine (hI.pull Q.p) R) ha ht hB η hθ
  obtain ⟨σ, s₁, -, s₂⟩ := exists_section_sectionZeroSet_eq_range₂ Q.a1 0
  obtain ⟨ξ', hξ'⟩ := η.cω.exists_comp_toSchemeWithComplexHom_eq σ 0 (DerivedArrowOver.id y.L) s₁ (add_zero 0)
  have cξ' := isCartesianOfDegree_left_of_composite hξ' (DerivedArrowOver.id_isCartesianOfDegree _) η.cω
  obtain ⟨γ'⟩ := ShriekGysinData.nonempty (hζ.fn (Q.j ≫ Q.p)) s₁ s₂ cξ' bE z
  rw [toSchemeWithComplexHom_id] at hξ'
  have key : ∀ ⦃M : D Λ S⦄, Bdd M → ∀ ⦃K : D Λ Q.A⦄ (χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M), χ.IsCartesianOfDegree →
      ∃ (x : ShriekPushforward Q K) (g : DerivedArrowOver (𝟙 S) 2 x.L M), g.IsCartesianOfDegree ∧ ∀ (m : ℤ) (a : DerivedArrowOver (𝟙 S) m M y.L) (V : DerivedArrowOver (𝟙 Q.A) m K η.x.L),
        toSchemeWithComplexHom V ≫ toSchemeWithComplexHom η.ω = toSchemeWithComplexHom χ ≫ toSchemeWithComplexHom a → ∃ W : DerivedArrowOver (𝟙 S) m x.L z.L, toSchemeWithComplexHom g ≫ toSchemeWithComplexHom a = toSchemeWithComplexHom W ≫ toSchemeWithComplexHom γ'.b ∧
          x.Map y (V.comp η.β.b (𝟙 _) (m + 2)) (W.comp θ (𝟙 _) (m + 2)) := by
    intro M hM K χ hχ
    obtain ⟨x⟩ := nonempty_shriekPushforward_of_bdd Q (hχ.bdd hM)
    obtain ⟨ξ, hξ⟩ := hχ.exists_comp_toSchemeWithComplexHom_eq σ 0 (DerivedArrowOver.id M) s₁ (add_zero 0)
    obtain ⟨γ⟩ := ShriekGysinData.nonempty (hζ.fn (Q.j ≫ Q.p)) s₁ s₂ (isCartesianOfDegree_left_of_composite hξ (DerivedArrowOver.id_isCartesianOfDegree _) hχ) (hχ.bdd hM) x
    rw [toSchemeWithComplexHom_id] at hξ
    refine ⟨x, γ.b, shriekGysinData_isCartesianOfDegree hζ hM hχ γ, fun m a V hV => ?_⟩
    obtain ⟨W, hW⟩ := x.exists_map z V
    have e : ξ.comp V σ m = a.comp ξ' σ m := η.cω.shiftedHom_cancel (by
      rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, Category.assoc, hV, hξ', reassoc_of% hξ, Category.comp_id])
    rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at e
    exact ⟨W, γ.nat γ' cξ' e hW, ShriekPushforward.map_comp hW hθ⟩
  refine ⟨⟨η.x.L, η.ω, η.β.b, η.cω, fun M hM K χ hχ m v => ?_, fun M hM K χ hχ m a a' V V' hV hV' h => ?_⟩⟩
  · obtain ⟨x, g, cg, H⟩ := key hM χ hχ
    obtain ⟨w, hw⟩ := x.exists_map y v
    obtain ⟨W₀, hW₀⟩ := cθ.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) m w (Category.id_comp _) rfl
    obtain ⟨a, ha⟩ := cg.isPush_of_isIso_of_isCartesianOfDegree.exists_toSchemeWithComplexHom_comp_eq (𝟙 S) m (W₀.comp γ'.b (𝟙 S) (m + 2)) (Category.id_comp _) (by omega)
    obtain ⟨V, hV⟩ := η.cω.exists_comp_toSchemeWithComplexHom_eq (𝟙 _) m (χ.comp a (Q.j ≫ Q.p) m) (Category.id_comp _) (add_zero _)
    rw [toSchemeWithComplexHom_comp] at ha hV
    obtain ⟨W, h₃, h₄⟩ := H m a V hV
    obtain rfl : W = W₀ := (shriekGysinData_isCartesianOfDegree hζ bL η.cω γ').shiftedHom_cancel (h₃.symm.trans ha)
    obtain rfl : W.comp θ (𝟙 _) (m + 2) = w := toSchemeWithComplexHom_inj (by rw [toSchemeWithComplexHom_comp, hW₀])
    refine ⟨a, V, hV, ?_⟩
    rw [← (existsUnique_map_shriekPushforward Q hζ hM hχ hB x y _).unique h₄ hw, toSchemeWithComplexHom_comp]
  · obtain ⟨x, g, cg, H⟩ := key hM χ hχ
    obtain ⟨W, h₃, h₄⟩ := H m a V hV
    obtain ⟨W', h₃', h₄'⟩ := H m a' V' hV'
    have e : V.comp η.β.b (𝟙 _) (m + 2) = V'.comp η.β.b (𝟙 _) (m + 2) := toSchemeWithComplexHom_inj (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, h])
    rw [e] at h₄
    have e' := (ProjLineCartesianSquare.id Q).map_unique h₄ h₄'
    rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at e'
    obtain rfl := cθ.shiftedHom_cancel e'
    exact cg.isPush_of_isIso_of_isCartesianOfDegree.shiftedHom_cancel (h₃.trans h₃'.symm)

theorem push_le [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {K : D Λ Q.P} {L : D Λ S} {φ : DerivedArrowOver Q.p 0 K L}
    (hφ : φ.IsPush) (hK : Bdd K) (b : ℤ) [K.IsLE b] : L.IsLE (b + 2) := by
  have hI : EtaleCohomologyTheory.Inv (l ^ k) S := hζ.isUnit_prime_pow_of_prim hΛ.pr hΛ.pos
  refine isLE_of_small _ _ fun x _ => (isLE_iff_hypercohomology _ _).2 fun n hn => ?_
  have hl : (l : x.Ω) ≠ 0 :=
    (gam_prim_unit hΛ.pr hΛ.pos ((hζ.fn x.x).map (Scheme.ΓSpecIso (.of x.Ω)).hom.hom)).ne_zero
  obtain ⟨Q₁, G, a, sqP, -, -⟩ := Q.exists_projLine_isPullback x.x
  obtain ⟨φ', B⟩ := exists_isBC sqP φ _ _ (DerivedArrowOver.cart_isCartesianOfDegree G _) (DerivedArrowOver.cart_isCartesianOfDegree x.x _)
  have p := ((properBaseChange_projLine hI Q).baseChangeAlong_of_properBaseChange x.x _ _ _ _ B hK hφ).acyc
  have g : Good Λ 1 Q₁.p := ⟨Q₁.smooth, inferInstance, properBaseChange_projLine (hI.pull x.x) Q₁⟩
  have := subsingleton_HH_of_sheaf_vanishing 2 (fun F n hn => g.cd hl F n (by omega)) ((derivedEtalePullback Λ G).obj K) ((DerivedArrowOver.cart_isCartesianOfDegree G K).bdd hK) b n
    (by omega)
  exact (p n n (zero_add n)).1.subsingleton
end VanishingOffClosed

variable (Λ : Type) [Field Λ] (l : ℕ)
theorem projectiveLine_finiteness_of_compact [hΛ : Coef Λ l 1] (cd : ConstructibleComplexCalculus Λ) (f1a : ConstructibleImpliesCompact Λ) (f1b : BoundedCompactConstructible Λ) : ProjectiveLineFiniteness Λ l := by
  rintro S _ _ - ⟨ζ, hζ⟩ Q K L φ hφ hK
  have hζ : Prim (l ^ 1) ζ := by rwa [pow_one]
  have := Q.isQuasiCompactSeparated_affineLine; have := Q.isQuasiCompactSeparated_projLine
  have := Q.a1.fin.smooth
  have : Smooth (Q.j ≫ Q.p) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Q.A := LocallyOfFiniteType.isLocallyNoetherian (Q.j ≫ Q.p)
  have : IsNoetherian Q.A := {}
  have := IsAff.isAffineHom Q.a1
  have : QuasiCompact Q.j := QuasiCompact.of_comp Q.j Q.p
  obtain ⟨i, hi, hr⟩ := VanishingOffClosed.exists_inf Q
  have : IsClosedImmersion (i ≫ Q.p) := by rw [hi]; infer_instance
  have : IsClosedImmersion i := IsClosedImmersion.of_comp i Q.p
  obtain ⟨a, b, ha, hb⟩ := hK.1
  obtain ⟨J, P, R, hs, hρ, hge, hle⟩ := exists_res_tri (Λ := Λ) (T := (Set.range Q.j)ᶜ)
    Q.j.isOpenEmbedding.isOpen_range.isClosed_compl K
  have bJ : Bdd J := ⟨a, (hge a ha).1⟩
  obtain ⟨L₁, L₂, L₃, T, φ₁, φ₂, φ₃, -, p₁, p₂, p₃⟩ := Tri.exists_push R Q.p bJ ⟨a, ha⟩
  have c₃ : IsConstructibleComplex L₃ := by
    obtain ⟨ψ, hψ, -, -⟩ := IsRes.exists_push i (hr ▸ hρ) (DerivedArrowOver.cart_isCartesianOfDegree i K)
    exact (cd.iso _ (hψ.comp p₃ hi (add_zero 0)).isCartesianOfDegree_of_isPush_of_isIso).1 (cd.cart i _ (DerivedArrowOver.cart_isCartesianOfDegree i K) hK)
  have c₁ : IsConstructibleComplex L₁ := by
    have cB := cd.cart Q.j _ (DerivedArrowOver.cart_isCartesianOfDegree Q.j K) hK
    have := (hle b hb).1
    obtain ⟨a', ha'⟩ := p₁.bdd bJ
    obtain ⟨z⟩ := VanishingOffClosed.adj Q hζ ((DerivedArrowOver.cart_isCartesianOfDegree Q.j K).bdd ⟨a, ha⟩)
      ⟨J, _, hs.isExt0 Q.j (DerivedArrowOver.cart_isCartesianOfDegree Q.j K), L₁, φ₁, p₁⟩
    exact f1b _ ⟨a', b + 2, ha', VanishingOffClosed.push_le Q hζ p₁ bJ b⟩ (z.cpt (f1a _ cB))
  obtain ⟨ι, hι⟩ := (hφ.bij (𝟙 S) Q.p (Category.comp_id _) 0 0 rfl L₂).2 φ₂
  have c : ι.IsCartesianOfDegree := isCartesianOfDegree_of_push_comm hφ p₂ (DerivedArrowOver.id_isCartesianOfDegree _) (hι.trans (DerivedArrowOver.id_comp φ₂).symm)
  exact (cd.iso ι c).2 ((cd.tri T).2.1 c₁ c₃)
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ProjectiveSpaceDimension
attribute [local instance] MvPolynomial.gradedAlgebra in
theorem trdeg_le_of_projSpace_point {κ : Type} [Field κ] (M : ℕ) (Ω : Type) [Field Ω] [Algebra κ Ω] (x : Sp Ω ⟶ PP κ M)
    (hx : x ≫ ProjSpace.π κ M = specMapOfRingHom₂ (algebraMap κ Ω)) (hp : IsPreimmersion x) : Algebra.trdeg κ Ω ≤ (M + 1 : ℕ) := by
  have hcov := (ProjSpace.affineOpenCover κ M).openCover.covers (x (IsLocalRing.closedPoint Ω))
  obtain ⟨j, hj⟩ : ∃ j : Fin (M + 1), x (IsLocalRing.closedPoint Ω) ∈
      Set.range (Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one κ M j) one_pos) := ⟨_, hcov⟩
  let ι := Proj.awayι _ (MvPolynomial.X j) (ProjSpace.X_mem_one κ M j) one_pos
  have hr : Set.range x ⊆ Set.range ι := by
    rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]; exact hj
  let y := IsOpenImmersion.lift ι x hr
  have hy : y ≫ ι = x := IsOpenImmersion.lift_fac _ _ _
  have : LocallyQuasiFinite (y ≫ ι) := by rw [hy]; infer_instance
  have := LocallyQuasiFinite.of_comp y ι
  obtain ⟨θ, hθ⟩ := Spec.map_surjective y
  have hq : θ.hom.QuasiFinite := by
    have : LocallyQuasiFinite (Spec.map θ) := by rw [hθ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).1 this
  let π : MvPolynomial (Fin (M + 1)) κ →ₐ[κ] _ := MvPolynomial.aeval (ProjSpace.ratio κ M j)
  have hπ : Function.Surjective π := by
    have h1 := ProjSpace.adjoin_range_ratio κ M j
    rw [Algebra.adjoin_range_eq_range_aeval] at h1
    exact AlgHom.range_eq_top _ |>.1 h1
  have hκ : θ.hom.comp (algebraMap κ _) = algebraMap κ Ω := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap κ _) ≫ θ) = specMapOfRingHom₂ (algebraMap κ Ω) := by
      rw [Spec.map_comp, hθ, ← ProjSpace.awayι_comp_π, ← Category.assoc, hy, hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  let ψ : MvPolynomial (Fin (M + 1)) κ →ₐ[κ] Ω :=
    { (θ.hom.comp (π : _ →+* _)) with
      commutes' := fun r => by
        have := congr($hκ r); simpa [π] using this }
  exact ExtensionByZeroVanishing.trdeg_le_of_quasiFinite ψ (hq.comp (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _ hπ)))

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem isLE_push_projectiveSpace {R : Type} [CommRing R] (h : IsUnit (l : R)) (M : ℕ) {K : D Λ (PP R M)} {L : D Λ (Sp R)}
    {φ : DerivedArrowOver (ProjSpace.π R M) 0 K L} (hφ : φ.IsPush) (hK : Bdd K) (b : ℤ) [K.IsLE b] :
    L.IsLE (b + 2 * (M + 1 : ℕ)) := by
  have hn : IsUnit (((l ^ k : ℕ)) : R) := by rw [Nat.cast_pow]; exact h.pow k
  have hP : UniversalPushforwardBaseChange Λ (ProjSpace.π R M) := properBaseChange_projSpace hn M
  refine isLE_of_small L _ fun x _ => ?_
  obtain ⟨θ, hθ⟩ := Spec.map_surjective x.x
  let _ : Algebra R x.Ω := θ.hom.toAlgebra
  have sq : IsPullback (ProjSpace.map R x.Ω M) (ProjSpace.π x.Ω M) (ProjSpace.π R M) x.x := by
    have e : Spec.map (CommRingCat.ofHom (algebraMap R x.Ω)) = x.x := by rw [← hθ]; rfl
    exact e ▸ ProjSpace.isPullback_map R x.Ω M
  obtain ⟨φ', hφ'⟩ := (hP.baseChangeAlong_of_properBaseChange x.x).push sq hφ hK (DerivedArrowOver.cart_isCartesianOfDegree _ K)
  have hl : (l : x.Ω) ≠ 0 := by
    have := h.map θ.hom
    rw [map_natCast] at this
    exact this.ne_zero
  have hc : (DerivedArrowOver.cartesianArrow (ProjSpace.map R x.Ω M) K).IsCartesianOfDegree := DerivedArrowOver.cart_isCartesianOfDegree _ K
  have hK' : Bdd ((derivedEtalePullback Λ (ProjSpace.map R x.Ω M)).obj K) := hc.bdd hK
  have : ((derivedEtalePullback Λ (ProjSpace.map R x.Ω M)).obj K).IsLE b := EtaleCohomologyTheory.IsCartesianOfDegree.isLE hc b b (add_zero b)
  have pr : IsProper (ProjSpace.π x.Ω M) := IsProj.isProper ⟨M, 𝟙 _, inferInstance, Category.id_comp _⟩
  refine (isLE_iff_hypercohomology _ _).2 fun n hn => ?_
  have := subsingleton_HH_of_sheaf_vanishing (2 * (M + 1 : ℕ)) (fun F n hn => cohomologicalDim_proper hl (ProjSpace.π x.Ω M) (hP.bc sq) (M + 1)
    (fun Ω' _ _ x' h₁ h₂ => trdeg_le_of_projSpace_point M Ω' x' h₁ h₂) F n hn) _ hK' b n (by omega)
  exact (hφ'.acyc n n (zero_add n)).1.subsingleton
end ProjectiveSpaceDimension
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructiblePushforward
variable {Λ : Type} [Field Λ] {P Q S : SmallScheme₂}
open Pretriangulated

theorem cons_mid (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsNoetherian Y] (T : ShortComplex (Sh Λ Y)) (hT : T.Exact)
    (h₁ : Cons T.X₁) (h₃ : Cons T.X₃) : Cons T.X₂ := by
  let T' : ShortComplex (Sh Λ Y) := ShortComplex.mk T.f (factorThruImage T.g) (by
    rw [← cancel_mono (image.ι T.g)]; simp [T.zero])
  let m : T' ⟶ T := ⟨𝟙 _, 𝟙 _, image.ι T.g, by simp [T'], by simp [T']⟩
  have hT' : T'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono m).2 hT
  have : IsNoetherianObject T.X₃ := (hN _).1 h₃
  have : IsNoetherianObject T'.X₃ := isNoetherianObject_of_mono (image.ι T.g)
  exact hB.2.1 T' hT' h₁ ((hN _).2 this) (inferInstanceAs (Epi (factorThruImage T.g)))

theorem cons_tri (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsNoetherian Y] {L₁ L₂ L₃ : D Λ Y} (R : Tri L₁ L₂ L₃)
    (n n' : ℤ) (hn : n + 1 = n') (h₃ : Cons (hs L₃ n)) (h₂ : Cons (hs L₂ n')) : Cons (hs L₁ n') := by
  obtain ⟨a, b, c, hd, -, -, -⟩ := R.dist
  let F := DerivedCategory.homologyFunctor (Sh Λ Y) 0
  exact cons_mid hB hN _ (F.homologySequence_exact₁ (Triangle.mk a b c) hd n n' hn) h₃ h₂

theorem push_cons (hC : ConstructibleComplexCalculus Λ) {f : P ⟶ S} {n m : ℤ} {K : D Λ P} {L₀ L : D Λ S} {φ₀ : DerivedArrowOver f n K L₀} {φ : DerivedArrowOver f m K L}
    (h₀ : φ₀.IsPush) (h : φ.IsPush) (hL : IsConstructibleComplex L₀) : IsConstructibleComplex L := by
  obtain ⟨e, he⟩ := (h₀ (m - n) m (by omega) L).2 φ
  dsimp only at he
  have c : e.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id f) (by omega) (he ▸ h) h₀)
  exact (hC.iso e c).1 hL

theorem isGE_push {f : P ⟶ S} (F : Sh Λ P) {L : D Λ S} {φ : DerivedArrowOver f 0 ((singleTerm₂ Λ P).obj F) L} (h : φ.IsPush) : L.IsGE 0 := by
  obtain ⟨L₀, φ₀, h₁, h₂⟩ := DerivedArrowOver.exists_push f ((singleTerm₂ Λ P).obj F) 0
  obtain ⟨e, he, -⟩ := push_unique h h₂
  exact IsCartesianOfDegree.isGE he 0 0 rfl

section
variable [IsQuasiCompactSeparated S] [IsNoetherian S] (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) (hF : StPushFin Λ)
  [IsQuasiCompactSeparated P] [IsNoetherian P] (π : P ⟶ S) (μ : Q ⟶ P) [IsFinite μ] [Surjective μ]
  (H : ∀ ⦃K : D Λ Q⦄ ⦃L : D Λ S⦄ (φ : DerivedArrowOver (μ ≫ π) 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L)
include hB hN hC hF H

theorem sheaf_step (m : ℕ) : ∀ (F : Sh Λ P), Cons F → ∀ ⦃L : D Λ S⦄ (φ : DerivedArrowOver π 0 ((singleTerm₂ Λ P).obj F) L), φ.IsPush →
    Cons (hs L ((m : ℤ) - 1)) := by
  induction m with
  | zero =>
    intro F _ L φ hφ
    have := isGE_push F hφ
    exact ConstructibleTriangles.cons_of_isZero (DerivedCategory.isZero_of_isGE L 0 _ (by simp))
  | succ m ih =>
    intro F hFc L φ hφ
    let A := (pb Λ μ).obj F
    let G := (push Λ μ).obj A
    let u : F ⟶ G := (etalePullbackPushAdj Λ μ).unit.app F
    have : Mono u := mono_unit μ F
    let T : ShortComplex (Sh Λ P) := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel u }
    have cA : Cons A := hB.2.2.1 μ F hFc
    have cG : Cons G := ((hF μ).1 A).1 cA
    have cC : Cons (cokernel u) := hB.1 (cokernel.π u) cG
    obtain ⟨L₁, L₂, L₃, R, φ₁, φ₂, φ₃, -, p₁, p₂, p₃⟩ := Tri.exists_push (T := Tri.ofSES hT) π (bounded_single₂ _) (bounded_single₂ _)
    have c₂ : IsConstructibleComplex L₂ := H ((DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ μ).counit.app A)).comp φ₂ (μ ≫ π) 0 rfl (by omega))
      (DerivedArrowOver.IsPush.comp (DerivedArrowOver.counit_isPush A) p₂ _ _) ((hC.singleTerm₂ _).2 cA)
    have h₁ := cons_tri hB hN R ((m : ℤ) - 1) ((m + 1 : ℕ) - 1) (by push_cast; omega) (ih _ cC φ₃ p₃) (c₂.2 _)
    obtain ⟨e, he, -⟩ := push_unique hφ p₁
    exact hB.1 ((ConstructibleTriangles.cohomologySheafCartesianIso e he _ _ (zero_add _)) ≪≫ (etalePullbackIdIso Λ S).app _).inv h₁

variable (bd : ∀ ⦃K : D Λ P⦄ ⦃L : D Λ S⦄ (φ : DerivedArrowOver π 0 K L), φ.IsPush → Bd K → Bd L)
include bd

theorem sheaf_cons (F : Sh Λ P) (hc : Cons F) {L : D Λ S} (φ : DerivedArrowOver π 0 ((singleTerm₂ Λ P).obj F) L) (hφ : φ.IsPush) : IsConstructibleComplex L := by
  refine ⟨bd φ hφ ⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩
  by_cases hn : n < 0
  · have := isGE_push F hφ
    exact ConstructibleTriangles.cons_of_isZero (DerivedCategory.isZero_of_isGE L 0 _ hn)
  · have := sheaf_step hB hN hC hF π μ H (n + 1).toNat F hc φ hφ
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this

theorem cover_step (K : D Λ P) (hK : IsConstructibleComplex K) : ∀ (m : ℤ) ⦃L : D Λ S⦄ (φ : DerivedArrowOver π m K L), φ.IsPush → IsConstructibleComplex L := by
  refine hC.dev (fun K => ∀ (m : ℤ) ⦃L : D Λ S⦄ (φ : DerivedArrowOver π m K L), φ.IsPush → IsConstructibleComplex L) ?_ ?_ ?_ K hK
  · intro K L n a ha
    have key : ∀ ⦃K L : D Λ P⦄ (n : ℤ) (a : DerivedArrowOver (𝟙 P) n K L), a.IsCartesianOfDegree →
        (∀ (m : ℤ) ⦃M : D Λ S⦄ (φ : DerivedArrowOver π m K M), φ.IsPush → IsConstructibleComplex M) →
        ∀ (m : ℤ) ⦃M : D Λ S⦄ (φ : DerivedArrowOver π m L M), φ.IsPush → IsConstructibleComplex M := fun K L n a ha h m M φ hφ =>
      h (n + m) (a.comp φ π (n + m) (Category.id_comp π) rfl)
        (DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ha) hφ _ _)
    obtain ⟨b, hb⟩ := (ha.bij (𝟙 P) (𝟙 P) (Category.id_comp _) (-n) 0 (by omega) L).2 (DerivedArrowOver.id L)
    dsimp only at hb
    have hc : b.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (by omega) (hb ▸ DerivedArrowOver.id_isCartesianOfDegree L) ha
    exact ⟨key n a ha, key (-n) b hc⟩
  · intro K₁ K₂ K₃ T c₁ c₃ h₁ h₃ m L φ hφ
    have b₁ : Bdd K₁ := ⟨c₁.1.choose, c₁.1.choose_spec.choose_spec.1⟩
    have b₃ : Bdd K₃ := ⟨c₃.1.choose, c₃.1.choose_spec.choose_spec.1⟩
    obtain ⟨L₁, L₂, L₃, R, φ₁, φ₂, φ₃, -, p₁, p₂, p₃⟩ := Tri.exists_push (T := T) π b₁ (T.bdd₂ b₁ b₃)
    exact push_cons hC p₂ hφ ((hC.tri R).2.1 (h₁ 0 φ₁ p₁) (h₃ 0 φ₃ p₃))
  · intro F hc m L φ hφ
    obtain ⟨L₀, φ₀, -, h₀⟩ := DerivedArrowOver.exists_push π ((singleTerm₂ Λ P).obj F) 0
    exact push_cons hC h₀ hφ (sheaf_cons hB hN hC hF π μ H bd F hc φ₀ h₀)
end
end ConstructiblePushforward
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ProjectiveSpaceBoundedness
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem bounded_push_projectiveSpace [hΛ : Coef Λ l 1] {R : Type} [CommRing R] (h : IsUnit (l : R)) (M : ℕ) ⦃K : D Λ (PP R M)⦄ ⦃L : D Λ (Sp R)⦄
    (φ : DerivedArrowOver (ProjSpace.π R M) 0 K L) (hφ : φ.IsPush) (hK : Bd K) : Bd L := by
  obtain ⟨a, b, h₁, h₂⟩ := hK
  obtain ⟨c, hc⟩ := hφ.bdd ⟨a, h₁⟩
  exact ⟨c, _, hc, ProjectiveSpaceDimension.isLE_push_projectiveSpace h M hφ ⟨a, h₁⟩ b⟩

theorem exists_isGE_of_constructible {X : SmallScheme₂} {K : D Λ X} (h : IsConstructibleComplex K) : ∃ a, K.IsGE a := by
  obtain ⟨⟨a, b, h₁, -⟩, -⟩ := h
  exact ⟨a, h₁⟩

theorem isProper_projSpace_pi (R : Type) [CommRing R] (M : ℕ) : IsProper (ProjSpace.π R M) :=
  IsProj.isProper ⟨M, 𝟙 _, inferInstance, Category.id_comp _⟩

instance (R : Type) [CommRing R] [IsNoetherianRing R] (M : ℕ) : IsNoetherian (PP R M) := by
  have := isProper_projSpace_pi R M
  have : IsLocallyNoetherian (PP R M) := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π R M)
  have : CompactSpace (PP R M) := (IsQuasiCompactSeparated.of_hom (ProjSpace.π R M)).qc
  exact {}

instance (R : Type) [CommRing R] (M : ℕ) : IsQuasiCompactSeparated (PP R M) := by
  have := isProper_projSpace_pi R M
  exact IsQuasiCompactSeparated.of_hom (ProjSpace.π R M)

theorem constructible_push_projectiveSpace [hΛ : Coef Λ l 1] (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) (hF : StPushFin Λ) (hP : ProjectiveLineFiniteness Λ l)
    (R : Type) [CommRing R] [IsNoetherianRing R] (h : IsUnit (l : R)) (hζ : ∃ ζ : R, Prim l ζ) (M : ℕ) :
    ∀ ⦃K : D Λ (PP R M)⦄ ⦃L : D Λ (Sp R)⦄ (φ : DerivedArrowOver (ProjSpace.π R M) 0 K L), φ.IsPush → IsConstructibleComplex K → IsConstructibleComplex L := by
  induction M with
  | zero =>
    have := isFinite_projSpace_zero R
    exact fun K L φ hφ hK => ((hF (ProjSpace.π R 0)).2 φ hφ).1 hK
  | succ M ih =>
    obtain ⟨Q⟩ := P1.nonempty (PP R M)
    obtain ⟨μ, h₁, h₂, h₃⟩ := exists_mu R M Q
    have inv : EtaleCohomologyTheory.Inv l (PP R M) := (inv_of_isUnit h).pull (ProjSpace.π R M)
    have root : ∃ ζ : Γ(PP R M, ⊤), Prim l ζ := by
      obtain ⟨ζ, hz⟩ := hζ
      exact ⟨_, (hz.map (Scheme.ΓSpecIso (.of R)).inv.hom).fn (ProjSpace.π R M)⟩
    intro K L φ hφ hK
    refine ConstructiblePushforward.cover_step hB hN hC hF (ProjSpace.π R (M + 1)) μ ?_ (bounded_push_projectiveSpace h (M + 1)) K hK 0 φ hφ
    intro K L φ hφ hK
    obtain ⟨a, ha⟩ := exists_isGE_of_constructible hK
    obtain ⟨L₁, φ₁, -, p₁⟩ := DerivedArrowOver.exists_push Q.p K a
    obtain ⟨ψ, hψ⟩ := (p₁.bij (ProjSpace.π R M) (μ ≫ ProjSpace.π R (M + 1)) h₃.symm 0 0 rfl L).2 φ
    dsimp only at hψ
    exact ih ψ (DerivedArrowOver.IsPush.of_comp h₃.symm rfl (hψ ▸ hφ) p₁) (hP inv root Q φ₁ p₁ hK)

end ProjectiveSpaceBoundedness
open ProjectiveSpaceBoundedness
variable {Λ : Type} [Field Λ] {l : ℕ}

theorem f2_of [hΛ : Coef Λ l 1] (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) (hC : ConstructibleComplexCalculus Λ) (hF : StPushFin Λ) (hP : ProjectiveLineFiniteness Λ l) :
    ProperPushforwardConstructible Λ l := by
  intro R _ _ h hζ X f hf K L φ hφ hK
  obtain ⟨M, i, hi, rfl⟩ := hf
  obtain ⟨K₁, ψ, p, -, -⟩ := exists_push_integral i K
  obtain ⟨χ, hχ⟩ := (p.bij (ProjSpace.π R M) (i ≫ ProjSpace.π R M) rfl 0 0 rfl L).2 φ
  dsimp only at hχ
  exact constructible_push_projectiveSpace hB hN hC hF hP R h hζ M χ (DerivedArrowOver.IsPush.of_comp rfl rfl (hχ ▸ hφ) p) (((hF i).2 ψ p).1 hK)

theorem fin_of [hΛ : Coef Λ l 1] (hP : StPt Λ) (hF : ProperPushforwardConstructible Λ l) : StFin Λ l := by
  intro κ _ _ hl X f hf K hK n
  obtain ⟨a, ha⟩ := exists_isGE_of_constructible hK
  obtain ⟨L, φ, -, p⟩ := DerivedArrowOver.exists_push f K a
  obtain ⟨ζ, hζ⟩ := exists_prim_pow_of_isAlgClosed (κ := κ) (l := l) (k := 1) hl
  have hL : IsConstructibleComplex L := hF κ (isUnit_iff_ne_zero.2 hl) ⟨ζ, by rwa [pow_one] at hζ⟩ f hf φ p hK
  have : Finite Λ := by
    obtain ⟨e⟩ := hΛ.iso
    have : NeZero (l ^ 1) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
    exact Finite.of_equiv _ e.symm.toEquiv
  have := ((hP this κ L).1 hL).2 n
  exact Finite.of_surjective _ (p.acyc n n (zero_add n)).2
end EtaleDuality
end
end
