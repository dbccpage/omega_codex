import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.ReductionOverDisc
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part29

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (IsLatticePreservingMatrix IsCutOutOfCurves₂ exists_embedding_relations_mod_range exists_lift_constant_automorphism_near_one)
theorem l8_s1 {R U E : Type} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup E] [Module R E] {r : ℕ} (G : E →ₗ[R] E) (p : U →ₗ[R] U) (y : Fin r → U →ₗ[R] E) (u w : Fin r → U)
    (h1 : ∀ k, y k ∘ₗ p = G ∘ₗ y k) (h2 : ∀ k, p (u k) = u k + w k) (h3 : ∑ k, y k (w k) = 0) : G (∑ k, y k (u k)) = ∑ k, y k (u k) := by
  have h : ∀ k, G (y k (u k)) = y k (u k) + y k (w k) := fun k => by rw [← map_add, ← h2]; exact (LinearMap.congr_fun (h1 k) (u k)).symm
  rw [map_sum, Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, h3, add_zero]
theorem l8_s2 {R U Z : Type} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup Z] [Module R Z] (ι : U →ₗ[R] Z) {P A B : U} {z : Z} (h1 : z = ι P) (h2 : z = ι A + ι B) :
    ι (P - (A + B)) = 0 := by rw [map_sub, map_add, ← h1, ← h2, sub_self]
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F W : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem l8_tt {z} (h : ∀ γ, Λ.P.θ (c.S.V.lg γ z) = 0) : z ∈ c.ι.range := by
  replace h : lg0 c.S z = 0 := r_h (projection_log_eq_log z) fun γ _ => (r_th γ z).symm.trans (h γ)
  have n := (hN1 c.S.K c.S.C.toCe).2.2
  obtain ⟨x, x1, x2, -, e⟩ := ((n 1 zero_le_one).1 _).1 (z.1 0).2
  obtain ⟨-, -, L, o, v⟩ := hN3 l c.S.K c.S.C.toCe (bundledCover_splitting_padic_condition hL3 c.S)
  obtain ⟨d, _, v⟩ := v _ x2
  have u : U1 (1 + x) := by simpa [U1] using x2
  obtain ⟨y, w⟩ := exists_torsionBasis_of_level_zero hD2 c.X T (l ^ d • z) ((v _ (((n _ (norm_nonneg x)).1 _).2 ⟨x, x1, x2, le_rfl, e⟩)).2 ((congrArg L e).trans ((o _ u).trans (((congrArg c.S.V.L e).trans (c.S.V.md.2.2.1 _ u)).symm.trans h))))
  obtain ⟨m, w⟩ := q3_in c w
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at w
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 (pow_ne_zero d (Fact.out : l.Prime).ne_zero))).1 ⟨_, w⟩
theorem l8_pi {σ} (o : IsIsometryFixingField k σ) (z) : c.S.V.π (c.S.V.g σ z) = c.S.V.g σ (c.S.V.π z) := sub_eq_zero.1 ((hC2 l Λ.f c.r k Λ.ρ Λ.R c.S.K Λ.P c.S.D c.S.C c.S.V _).2
  (fun n => ((hD2 l Ω κ F b M k c.r c.S.D c.S.K τ c.S.C c.X).1 n).imp fun δ h => ⟨h.1, fun y u v => (h.2 y u v).1⟩) fun γ => by
    rw [map_sub, ((c.S.V.pe γ).2 _).1, ((c.S.V.pe γ).1 _).2.2 σ o, ((c.S.V.pe γ).1 _).2.2 σ o, ((c.S.V.pe γ).2 _).1, ((Λ.P.ga σ o).2.2.2.2 _).2.2, sub_self])
set_option maxHeartbeats 1000000 in
theorem sectionNine_lemma13 {r : ℕ} {ι : W →ₗ[ℚ_[l]] Fin r → c.U} {g : Au l → End ℚ_[l] W} (eg : ∀ v i, c.S.V.π (c.ι (ι v i)) = ((ε : ℤ) * l) ^ Λ.f • c.ι (ι v i) ∧ ∀ σ, IsIsometryFixingField k σ → c.ι (ι (g σ v) i) = c.S.V.g σ (c.ι (ι v i)))
    (h : ∀ z, ∃ w, ∀ j ∈ c.lat, ∀ i, ∃ y : Fin r → c.lat, (∀ v, ∑ k, (y k).1 (ι v k) = 0) ∧ j ((z - ι w) i) = ∑ k, (y k).1 ((z - ι w) k)) (z : Fin r → c.S.Z) (o : ∀ i γ, Λ.P.θ (c.S.V.lg γ (z i)) = 0)
    (e : HoldsOnOpenSubgroup₂ fun σ => c.S.V.g σ ∘ z - z ∈ (c.ι.compLeft _ ∘ₗ ι).range) : z ∈ (c.ι.compLeft _ ∘ₗ ι).range := by
  have key : ∀ (U Z E I : Type) [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E] [Fintype I]
      (L : (U →ₗ[ℚ_[l]] E) → Prop) (Q : Au l → Prop) (io : U →ₗ[ℚ_[l]] Z) (φ : Z ≃ₗ[ℚ_[l]] Z) (G : Au l → Z →ₗ[ℚ_[l]] Z) (G' : Au l → E →ₗ[ℚ_[l]] E) (m : ℤ) (N : ℕ)
      (J : I → Z →ₗ[ℚ_[l]] E) (J' : I → E →ₗ[ℚ_[l]] Z) (ι : W →ₗ[ℚ_[l]] Fin r → U) (z : Fin r → Z), N ≠ 0 →
      (∀ x, (HoldsOnOpenSubgroup₂ fun σ => Q σ → G σ x = x) → x = 0) → (∀ x, (HoldsOnOpenSubgroup₂ fun σ => Q σ → G' σ x = x) → x = 0) →
      (∀ v i, φ (io (ι v i)) = m • io (ι v i) ∧ ∀ σ, IsIsometryFixingField k σ → io (ι (g σ v) i) = G σ (io (ι v i))) →
      (∀ z, ∃ w, ∀ j, L j → ∀ i, ∃ y : Fin r → Subtype L, (∀ v, ∑ k, (y k).1 (ι v k) = 0) ∧ j ((z - ι w) i) = ∑ k, (y k).1 ((z - ι w) k)) →
      (∀ i, z i ∈ io.range) → (HoldsOnOpenSubgroup₂ fun σ => G σ ∘ z - z ∈ (io.compLeft _ ∘ₗ ι).range) → (∀ σ, IsIsometryFixingField k σ → ∀ z, φ (G σ z) = G σ (φ z)) →
      (∀ z, φ z = m • z → N • z = ∑ s, J' s (J s z)) → (∀ s, L (J s ∘ₗ io)) →
      (∀ σ, IsIsometryFixingField k σ → ∃ p : End ℚ_[l] U, (∀ v, G σ (io v) = io (p v)) ∧ ∀ j, L j → j ∘ₗ p = G' σ ∘ₗ j) → (∀ v, io v = 0 → v = 0) →
      z ∈ (io.compLeft _ ∘ₗ ι).range := by
    clear e o z h eg ι
    intro U Z E I _ _ _ _ _ _ _ L Q io φ G G' m N J J' ι z n0 cZ cE eg h o e cm h2 hJ hp inj
    choose x hx using fun i => LinearMap.mem_range.1 (o i)
    obtain ⟨w, h⟩ := h x
    obtain ⟨u, q⟩ : ∃ u, x - ι w = u := ⟨_, rfl⟩
    rw [q] at h
    have f : HoldsOnOpenSubgroup₂ fun σ => IsIsometryFixingField k σ ∧ ∃ v, ∀ i, G σ (io (u i)) = io (u i) + io (ι v i) := (ev_and ⟨k, fun _ o => o⟩ e).imp fun _ s σ t => ⟨(s σ t).1, (s σ t).2.elim fun v n => ⟨v - g σ w + w, fun i => by
      rw [← q, map_add, map_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_add, map_sub, map_sub, map_sub, (eg w i).2 σ (s σ t).1, hx, show io (ι v i) = G σ (z i) - z i from congrFun n i]; abel⟩⟩
    refine ⟨w, funext fun i => .trans (sub_eq_zero.1 ((map_sub io _ _).symm.trans ((congrArg (io <| · i) q).trans ?_))).symm (hx i)⟩
    refine (smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ℚ_[l] N _).trans ((h2 _ (sub_eq_zero.1 (cZ _ (f.imp fun _ s σ t _ => ?_)))).trans (Finset.sum_eq_zero fun s _ => ?_)))).resolve_left
      (Nat.cast_ne_zero.2 n0)
    · obtain ⟨m', v, n⟩ := s σ t
      have e1 := (cm σ m' (io (u i))).symm.trans ((congrArg φ (n i)).trans ((map_add φ _ _).trans (congrArg (φ (io (u i)) + ·) (eg v i).1)))
      have e2 := (map_zsmul (G σ) m (io (u i))).trans ((congrArg (m • ·) (n i)).trans (smul_add _ _ _))
      exact (map_sub (G σ) _ _).trans ((congrArg₂ (· - ·) e1 e2).trans (add_sub_add_right_eq_sub _ _ _))
    obtain ⟨y, y1, y2⟩ := h _ (hJ s) i
    refine (congrArg (J' s) (y2.trans (cE _ (f.imp fun _ s σ t _ => ?_)))).trans (map_zero _)
    exact (s σ t).2.elim fun v n => (hp σ (s σ t).1).elim fun p pp => l8_s1 (G' σ) p (fun k => (y k).1) u (ι v) (fun k => pp.2 _ (y k).2)
      (fun k => sub_eq_zero.1 (inj _ (l8_s2 io (pp.1 _) (n k)))) (y1 v)
  refine Exists.elim c.ok.2.2.2 fun n h0 => Exists.elim h0 fun y h0 => Exists.elim h0 fun y' h0 => Exists.elim h0 fun N bl => ?_
  refine Exists.elim (hU4 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X n y y' N bl) fun _ h0 => Exists.elim h0 fun _ h0 =>
    Exists.elim h0 fun _ h0 => Exists.elim h0 fun J h0 => Exists.elim h0 fun J' hw => ?_
  refine @key c.U c.S.Z Λ.E.toSv.Z _ _ _ _ c.S.md _ Λ.E.toSv.md _ (fun j => j ∈ c.lat) _ c.ι c.S.V.π c.S.V.g Λ.E.V.g (((ε : ℤ) * l) ^ Λ.f) N J J' ι z (bl (c.X.w 0).1).1.1.ne'
    (fun x => (hC2 l Λ.f c.r k Λ.ρ Λ.R c.S.K Λ.P c.S.D c.S.C c.S.V x).1) (fun x => (hC2 l Λ.f 0 k Λ.ρ Λ.R Λ.E.K Λ.P Λ.E.D Λ.E.C Λ.E.V x).1) ?_ ?_ ?_ ?_ ?_ hw.2.1 ?_ ?_ ?_
  · exact eg
  · exact h
  · exact fun i => l8_tt c (o i)
  · exact e
  · exact fun _ m => l8_pi c m
  · exact fun s => comp_inclusion_mem_lattice c (AddSubgroup.subset_closure ⟨_, _, (hw.1 s).2.2.1⟩)
  · exact fun σ m => (q3_p3 c σ m).elim fun p pp => ⟨p, fun v => galois_apply_inclusion_eq Λ.E Λ.Y c.X T c.ι c.ok.2.1 c.ok.2.2.1 m _ _ (pp.1 v), pp.2⟩
  · exact fun v e => Subtype.ext (q4_inj c v e)
end
variable {p : ℕ} [Fact p.Prime] {κ Γ M : Type} [Field κ] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] {b : ConstantFieldWithResidueMap p (Qb p) κ} {i : padicAbsGaloisGroup p →* Au p} (bj : b.j = algebraMap _ _) (i1 : ∀ σ c, i σ c = σ • c)
  {π : Γ →* RingAut (Qb p)} {g : Γ →* End ℚ_[p] M}
include bj i1
set_option maxHeartbeats 1600000 in
theorem sectionNine_lemma11 (h : IsCutOutOfCurves₂ π g) (ct : ∀ z, ∀ᶠ γ in 𝓝 1, π γ z = z) : ∃ (X : Type) (_ : Field X) (_ : Algebra (Qb p) X) (T : PicardTorsionBasis p (Qb p) X) (t : X) (τ : Au p → ConstantPreservingAut₃ (Qb p) X) (k : FinitePadicSubfield p) (r d : ℕ) (ι : (Fin (d + 1) → M) →ₗ[ℚ_[p]] Fin r → Fin T.w → ℚ_[p]),
    Ac b.j k τ ∧ Transcendental (Qb p) t ∧ Injective ι ∧ (∃ U ∈ 𝓝 1, ∀ σ, IsIsometryFixingField k (i σ) → ∀ γ ∈ U, π γ = σ.toRingEquiv → ∀ v j, ι ((cq (π γ) • g γ) ∘ v) j = ms T (τ (i σ)) (ι v j)) ∧
      (∀ J : Finset X, ∀ᶠ γ in 𝓝 1, ∃ s, OnK s (π γ) ∧ (∀ z ∈ J, s.σ z = z) ∧ ∀ v j, ι ((cq (π γ) • g γ) ∘ v) j = ms T s (ι v j)) ∧ ∀ γ (σ : padicAbsGaloisGroup p), π γ = σ.toRingEquiv → ∃ (s : _) (A : Fin r → Fin r → End ℚ_[p] (Fin T.w → ℚ_[p])),
        AutLiesOver b s (i σ) ∧ s.σ t = t ∧ (∀ i j, IsRationalCorrespondence₂ T (A i j)) ∧ (∀ v i, ι ((cq (π γ) • g γ) ∘ v) i = ∑ j, ms T s (A i j (ι v j))) ∧ ∀ y j, (fun i => ms T s (A i j y)) ∈ ι.range := by
  classical
  obtain ⟨Ω, _, _, _, r, d, Ψ, ii, ⟨X₀, c0, m0⟩, ⟨J₀, hJ⟩, hA⟩ := h
  have ka := curveKummerClass_of_freeValues AbsoluteGenusZero.completeCurveMapsFreeValues_holds
  obtain ⟨X, t, le, cX, tt, hX⟩ := (constantsAndNormalCovering_holds p Ω X₀ c0).2 ⊥ inferInstance
  obtain ⟨T, _, Θ, t1, t2, t3, t4⟩ := germ_map_cyclotomic_twist_equivariant cX ge_holds ka kummerMapNaturality_holds (automorphismSumsCorrespondences_of_germsNatural ge_holds ka)
  replace t4 := fun a s o v => (t4 a s o v).1
  obtain ⟨⟨a1, am⟩, -, nx⟩ := ge_holds p Ω X₀ c0
  have lx : AbsoluteGenusZero.N.GermSpanOfClasses p X₀ ≤ Θ.range := t2 ▸ Submodule.span_mono fun x ⟨l, o⟩ => let ⟨⟨l', q⟩, z, _⟩ := nx X 1 cX le l x o; ⟨l', by simpa only [a1, End.one_apply] using (z l').1 q⟩
  obtain ⟨Θ', ti⟩ := Θ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 t1)
  have ti : ∀ x ∈ Θ.range, Θ (Θ' x) = x := by rintro _ ⟨v, rfl⟩; exact congrArg Θ (LinearMap.congr_fun ti v)
  obtain ⟨ι, u1⟩ : ∃ ι : (Fin (d + 1) → M) →ₗ[ℚ_[p]] Fin r → Fin T.w → ℚ_[p], ∀ v j, Θ (ι v j) = ∑ l, Ψ l (v l) j := ⟨Θ'.compLeft _ ∘ₗ ∑ l, Ψ l ∘ₗ .proj l, fun v j =>
    .trans (congrArg (Θ <| Θ' ·) (by simp)) (ti _ (sum_mem fun l _ => lx (m0 l _ j)))⟩
  have u2 (γ v j) : Θ (ι ((cq (π γ) • g γ) ∘ v) j) = cq (π γ) • ∑ l, Ψ l (g γ (v l)) j := by simp [u1, Finset.smul_sum]
  have u3 (γ) (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) Ω) (s) (e : a.1.2 = π γ) (o : ∀ z : X, a.1.1 z = s.σ z) (q : ∀ l v j, Ψ l (g γ v) j = ac p a (Ψ l v j)) (v j) : ι ((cq (π γ) • g γ) ∘ v) j = ms T s (ι v j) := t1 (by simp only [u2, t4 a s o, u1, map_sum, q, e])
  obtain ⟨k₂, τ, ac'⟩ := hA0 p _ κ X b (ka p Ω X cX).1
  obtain ⟨k, hk⟩ := ev_and ⟨k₂, fun _ o => o⟩ (eventually_exists_lift_action bj i1 cX ac' J₀)
  refine ⟨X, _, _, T, t, τ, k, r, d, ι, galoisAction_mono_of_isCurveGroupOver ac' fun σ o => (hk σ o).1, tt, fun v w o => ii (funext fun j => by simpa [u1] using congrArg (Θ <| · j) o), ⟨_, hJ, fun σ o γ q e => ?_⟩, fun J => ?_, fun γ σ e => ?_⟩
  · obtain ⟨a, e1, e2, e3⟩ := (hk _ o).2 σ rfl
    exact u3 γ a _ (e1.trans e.symm) e3 (q a (e1.trans e.symm) e2)
  · obtain ⟨B, hB⟩ := cX.1
    obtain ⟨Z, o⟩ := exists_lift_constant_automorphism_near_one cX (J₀ ∪ (B ∪ J.image Subtype.val))
    filter_upwards [hJ, (Z.eventually_all).2 fun z _ => ct z] with γ q e
    obtain ⟨a, e1, e2⟩ := o _ e
    obtain ⟨s, e3⟩ := CurveTowers.L.exists_kAut_restrict_of_fix_generators hB a fun z n => e2 z (by simp [n])
    exact ⟨s, e1 ▸ onConstants_of_restrict_eq e3, fun z n => Subtype.ext ((e3 z).symm.trans (e2 _ (by simp [n]))), u3 γ a s e1 e3 (q a e1 fun z n => e2 z (by simp [n]))⟩
  obtain ⟨A, e1, e2⟩ := hA X cX γ
  obtain ⟨a, s', e3, e4, e5⟩ := hX (π γ) (by rintro _ ⟨c, rfl⟩; rw [e]; exact σ.commutes c)
  have ai : ∀ x, ac p a (ac p a⁻¹ x) = x := fun x => by rw [← End.mul_apply, ← am, mul_inv_cancel, a1]; rfl
  have wl : ⨆ l, (Ψ l).range ≤ ι.range.map (Θ.compLeft _) := iSup_le fun l => by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨Pi.single l v, rfl⟩, funext fun j => (u1 _ j).trans ((Finset.sum_eq_single l (fun y _ u => by simp [u]) (by simp)).trans (by simp))⟩
  have w1 := fun v j => wl (e2 (Θ v) (t2.le ⟨v, rfl⟩) j)
  have w2 : ∀ l j v, Θ (Θ' (ac p a⁻¹ ((A l j).1 (Θ v)))) = ac p a⁻¹ ((A l j).1 (Θ v)) := fun l j v => ti _ (by
    obtain ⟨z, -, q⟩ := w1 v j
    refine ⟨(cq a⁻¹.1.2)⁻¹ • ms T s'.inv (z l), ?_⟩
    rw [map_smul, t4 a⁻¹ _ fun y => a.1.1.symm_apply_eq.2 ((e5 _).trans (congrArg _ (s'.σ.apply_symm_apply y))).symm, inv_smul_smul₀ (padicCyclotomicCharacter_ne_zero _), ← congrFun q l]; rfl)
  have w3 : ∀ l j v, Θ (ms T s' (Θ' (ac p a⁻¹ ((A l j).1 (Θ v))))) = cq (π γ) • (A l j).1 (Θ v) := fun l j v => by rw [t4 a _ e5, w2, ai, e3]
  refine ⟨s', fun l j => Θ' ∘ₗ ac p a⁻¹ ∘ₗ (A l j).1 ∘ₗ Θ, ⟨_, onConstants_of_restrict_eq e5, fun c => by rw [e3, e, bj]; exact (galois_apply_algebraMap_const i1 σ c).symm⟩, e4, fun l j => t3 (ac p a⁻¹ * (A l j).1) ?_ _ (w2 l j), fun v l => t1 ?_, fun v j => ?_⟩
  · refine Submodule.span_induction (p := fun x _ => ac p a⁻¹ * x ∈ RationalSpanOfAutomorphismsOver p id) ?_ (by simp) (fun _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
      (fun c _ _ a => by rw [Subfield.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ c a) (A l j).2
    rintro _ ⟨a', q, rfl⟩
    exact Submodule.subset_span ⟨a⁻¹ * a', funext fun c => a.1.2.symm_apply_eq.2 ((congrFun q c).trans (DFunLike.congr_fun e3 c).symm), am _ _⟩
  · rw [u2, map_sum]
    simp only [e1]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← map_sum, ← u1]; exact (w3 l j _).symm
  obtain ⟨z, q, q'⟩ := w1 v j
  exact Set.mem_of_eq_of_mem (funext fun l => t1 ((w3 l j v).trans ((congrArg _ (congrFun q' l).symm).trans (map_smul Θ _ _).symm))) (Submodule.smul_mem _ (cq (π γ)) q)
end ProPGrothendieck.ProPGrothendieckLemmas.L
