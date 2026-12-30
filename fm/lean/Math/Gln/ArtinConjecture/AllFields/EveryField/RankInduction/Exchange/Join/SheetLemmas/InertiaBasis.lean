import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient Function
variable {p : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [IsScal p O] [CommRing B] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

structure IsInert {v : WildPrime D.K} {r : ℕ} (γ : Fin r → Dec v.1) : Prop where
  mem : ∀ a, (γ a).1.1 ∈ v.1.place.I
  gen : ∀ H : Subgroup (Dec v.1), IsClosed (H : Set (Dec v.1)) → (∀ g : Dec v.1, g.1 ∈ Tors v.1 → g ∈ H) → (∀ a, γ a ∈ H) → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → g ∈ H
  dual : ∀ a, ∃ ν : Dec v.1 →ₜ* Multiplicative ℤ_[p], ∀ b, ν (γ b) = 1 ↔ b ≠ a

theorem exists_inert (v : WildPrime D.K) : ∃ (r : ℕ) (γ : Fin r → Dec v.1), IsInert γ := by
  obtain ⟨B⟩ := nonempty_locBasis D.f1 v.2
  have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1 (v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
  let l (g : Dec v.1) (i) := (B.l i g).toAdd
  have cl : Continuous l := continuous_pi fun i => (B.l i).2
  have add (a b) : l (a * b) = l a + l b := by ext; simp [l]
  have tors {a b} (e : l a = l b) : (a⁻¹ * b).1 ∈ Tors v.1 := (B.tors _).2 fun i => by rw [map_mul, map_inv, inv_mul_eq_one]; exact congrFun e i
  have img (H : Subgroup (Dec v.1)) (c : IsClosed (H : Set (Dec v.1))) : ∃ M : Submodule ℤ_[p] (_ → ℤ_[p]), ∀ x, x ∈ M ↔ x ∈ l '' H := by
    refine ⟨⟨⟨⟨l '' H, ?_⟩, 1, one_mem H, by ext; simp [l]⟩, fun a => ?_⟩, fun _ => .rfl⟩
    · rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨a * b, H.mul_mem x y, add a b⟩
    rintro _ ⟨g, m, rfl⟩
    exact PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • l g ∈ l '' H) a
      ((c.isCompact.image cl).isClosed.preimage (by fun_prop)) fun n => ⟨g ^ n, H.pow_mem m n, by ext; simp [l]⟩
  obtain ⟨M, hM⟩ := img ((v.1.place.I.subgroupOf _).subgroupOf _) (v.1.place.isClosed_I.preimage (continuous_subtype_val.comp continuous_subtype_val))
  obtain ⟨r, c, b, f, x, snf⟩ := M.smithNormalForm (Pi.basisFun ℤ_[p] _)
  choose γ i e using fun a => (hM _).1 (b a).2
  refine ⟨r, γ, i, fun H c t k g m => ?_, fun a => ⟨⟨.mk' (fun g => .ofAdd (c.coord (f a) (l g))) (by simp [add]), (c.coord (f a)).continuous_on_pi.comp cl⟩, fun k => ?_⟩⟩
  · obtain ⟨N, hN⟩ := img H c
    have : M ≤ N := Submodule.comap_subtype_eq_top.1 ((Submodule.eq_top_iff_forall_basis_mem b).2 fun a => (hN _).2 ⟨γ a, k a, e a⟩)
    obtain ⟨a, h, e⟩ := (hN _).1 (this ((hM _).2 ⟨g, m, rfl⟩))
    simpa using H.mul_mem h (t _ (tors e))
  have : x k ≠ 0 := fun z => b.ne_zero k (by simpa [z] using snf k)
  change c.coord (f a) (l (γ k)) = 0 ↔ _
  simp [e, snf, Finsupp.single_apply, this]

theorem char_epow [Algebra O B] [IsLocalRing B] [IsLocalHom (algebraMap O B)] {v : D.K.Prime} (h : ℤ) : IsChar fun g : Dec v => (epow O g.1 h : B) :=
  let ⟨l, e⟩ := Purity₃.ClearPoints.exists_log D
  ⟨fun _ _ => by simp [epow, mul_zpow], (IsCont.padic IsScal.p_mem (padicIntHom p O)
    (Units.continuous_val.comp (((ArtinSoluble.eps p).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).zpow h))).localHom (algebraMap O B),
    fun g t => by simp [epow, (e g).1 (Pres.hom_tors (l.comp ⟨(Dec v).subtype, continuous_subtype_val⟩) t)]⟩

section
variable {v : WildPrime D.K} {r : ℕ} {γ : Fin r → Dec v.1} (h : IsInert γ) [IsNoetherianRing B] {g : Dec v.1} (m : g.1.1 ∈ v.1.place.I)
include h m
theorem IsInert.ext {δ δ' : Dec v.1 → B} (a : IsChar δ) (b : IsChar δ') (e : ∀ i, δ (γ i) = δ' (γ i)) : δ g = δ' g :=
  let ⟨L⟩ := nonempty_locBasis D.f1 v.2
  let hom {δ : Dec v.1 → B} (h : IsChar δ) : Dec v.1 →* B := ⟨⟨δ, h.tors 1 ((L.tors _).2 fun _ => map_one _)⟩, h.mul⟩
  h.gen ((hom a).eqLocus (hom b)) (a.cont.isClosed_eq b.cont) (fun g t => (a.tors g t).trans (b.tors g t).symm) e g m

theorem IsInert.wt_mem (I : Ideal (𝕋 O D.K n)) (_ : IsNoetherianRing (_ ⧸ I)) (l : rel₀ O n S ≤ I) {i k} (e : ∀ a, (uT O D.K n).δ v (γ a) i - epow O (γ a).1 k ∈ I) :
    (uT O D.K n).δ v g i - epow O g.1 k ∈ I := by
  rcases eq_or_ne I ⊤ with rfl | t
  · trivial
  have := Ser.isCompleteNoetherianLocal_series_quotient t
  obtain ⟨B, _, _, _, f, _, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (f : 𝕋 O D.K n →ₐ[O] B),
      IsLocalHom f ∧ ∀ r, f r = 0 ↔ r ∈ I := ⟨_ ⧸ I, _, _, this, mkₐ O _, FlaggedLoci.local_mk _, fun _ => eq_zero_iff_mem⟩
  have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
  simp only [← ker, map_sub, sub_eq_zero, FlaggedLoci.map_epow] at e ⊢
  exact h.ext m (((rel₀_le_ker f).1 fun r m => (ker r).2 (l m)).1 v i) (char_epow k) e
end

theorem data_wt (v g i h) : data O D.K n ((uT O D.K n).δ v g i - epow O g.1 h) = (uS O D.K n).δ v g i - epow O g.1 h := by
  rw [map_sub, FlaggedLoci.map_epow, show data O D.K n ((uT O D.K n).δ v g i) = (uS O D.K n).δ v g i from congrArg (·.δ v g i) (map_data (O := O) (F := D.K) (n := n))]

theorem padic_zero [CharZero B] (j : ℤ_[p] →+* B) (x) : j x = 0 ↔ x = 0 := by
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by simp [e]⟩
  rw [PadicInt.unitCoeff_spec ne, map_mul, ((Units.isUnit _).map j).mul_right_eq_zero, ← Nat.cast_pow, map_natCast, Nat.cast_eq_zero] at e
  exact NeZero.ne _ e

theorem exists_move (U : IsUnobstructed₃ 𝔶 S) (h : Cond.At {} 𝔶) (N : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶) [Algebra O B] [IsDomain B] [CharZero B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f]
    (ker : RingHom.ker f = 𝔭) (ν : ∀ w : WildPrime D.K, Dec w.1 →ₜ* Multiplicative ℤ_[p]) (i) : ∃ d ∈ Tan (f.comp (data O _ n)) (hecke (Cond.locus {} 𝔶 S)),
      ∀ v g j k, d ((uT O D.K n).δ v g j - epow O g.1 k) = 0 ↔ j = i → ν v g = 1 := by
  obtain ⟨u, hu, H⟩ := U.exists_tan h N
  obtain ⟨d, hd, -, x⟩ := H f (N.ge.trans ker.ge) 0 (fun w g m => if m = i then algebraMap O B (padicIntHom p O (ν w g).toAdd) else 0)
    ⟨fun _ _ => rfl, fun w g g' => by ext m; simp [ite_add_ite], fun w m => by
      have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
      split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w).continuous)).localHom (algebraMap O B), .const 0],
      fun w g m => by ext; simp [Pres.hom_tors _ m], fun _ _ _ a => (a rfl).elim, fun _ => False.elim⟩
  refine ⟨d ∘ₗ (data O _ n).toLinearMap, ⟨(SerAux.tan_comp hd _).1, fun _ m => hd.2 _ m⟩, fun v g j k => ?_⟩
  have un : IsUnit ((uS O D.K n).δ v g j) := by
    simpa [Sol.co, Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g j)))))
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, data_wt, map_sub, epow, SerAux.tan_const hd, sub_zero, x, (un.map f).mul_left_eq_zero,
    mul_eq_zero_iff_left fun e => hu (ker.le e), ite_eq_right_iff]
  exact imp_congr_right fun _ => padic_zero ((algebraMap O B).comp (padicIntHom p O)) _

end ArtinAllFields.EF.RankInduction₂.Ex.SheetLemmas
