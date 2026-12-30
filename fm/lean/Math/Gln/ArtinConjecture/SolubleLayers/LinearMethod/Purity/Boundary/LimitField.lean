import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Boundary.Multivector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Purity₂.BoundaryIdentity
open Chars Multivectors
variable {p : ℕ} [Fact p.Prime] {B : Base p} {N L : LimitField p} {S : Set (Place p)} {A : Type}

section
variable [CommGroup A] [TopologicalSpace A] [T2Space A]

theorem map_cl_eq_one_of_trivial_on_locs (f : Cl L.toSubgroup S →ₜ* A) {g : 𝔾 p} (h : ∀ u, f (localToClassGroup B L S (B.pr L g) u) = 1) {x} (hx : x ∈ (B.place g).D) :
    f (cl _ S x) = 1 := by
  obtain ⟨l, hl, e⟩ := B.pr_eq_iff_place_mem_prime.1 (B.pr L g).prime_of_embedding_eq.symm
  obtain ⟨s, hs⟩ := B.mem_D.1 (e ▸ (Place.conj_mem_D_smul (g := l)).2 hx)
  rw [cl]; split_ifs with k; swap; · exact map_one f
  have m : B.dec (B.pr L g).emb s ∈ L.toSubgroup := hs ▸ mul_mem (mul_mem hl k) (inv_mem hl)
  rw [show toCl _ S ⟨x, k⟩ = toCl _ S ⟨_, m⟩ by
    rw [show (⟨_, m⟩ : L.toSubgroup) = ⟨l, hl⟩ * ⟨x, k⟩ * ⟨l, hl⟩⁻¹ from Subtype.ext hs, map_mul, map_mul, map_inv, mul_inv_cancel_comm]]
  have : f.comp ((toCl _ S).comp (B.loc L (B.pr L g).emb)) = 1 := onUnits_injective (ContinuousMonoidHom.ext h)
  exact DFunLike.congr_fun this ⟨s, (B.fixingSubgroup_fld L _).ge m⟩

theorem exists_locs_eq_toCl (v : B.PrimesAboveP L) (u) : ∃ x : L.toSubgroup, x.1 ∈ (B.place v.emb).D ∧ localToClassGroup B L S v u = toCl _ S x :=
  ⟨B.loc L v.emb (art _ u), B.mem_D.2 ⟨_, rfl⟩, rfl⟩

theorem triv_map (le : N.toSubgroup ≤ L.toSubgroup) (f : Cl L.toSubgroup S →ₜ* A) (v : B.PrimesAboveP N)
    (h : ∀ u, f (localToClassGroup B L S (B.pr L v.emb) u) = 1) (u) : f (Cl.map le subset_rfl (localToClassGroup B N S v u)) = 1 := by
  obtain ⟨x, m, e⟩ := exists_locs_eq_toCl (S := S) v u
  rw [e, ← cl_coe, Cl.map_cl _ _ x.2]; exact map_cl_eq_one_of_trivial_on_locs f h m
end

theorem isHom_cl [AddCommGroup A] [TopologicalSpace A] (f : Cl L.toSubgroup S →ₜ* Multiplicative A) :
    IsHom L.toSubgroup S fun g => (f (cl _ S g)).toAdd :=
  ⟨fun a ha b hb => by rw [cl_mul ha hb, map_mul]; rfl, continuousOn_iff_continuous_restrict.2 <|
    (continuous_toAdd.comp (f.comp (toCl _ S)).continuous).congr fun g => congrArg (fun a => (f a).toAdd) (cl_coe g).symm,
    fun w hw g hg _ => by rw [cl_eq_one_of_mem_I hw hg, map_one]; rfl⟩

variable {C Λ σ : Type} [CommRing Λ] [IsLocalRing Λ] [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsAlgClosed C] [Finite σ]
  [B.Over N.toSubgroup] [B.Over L.toSubgroup] [Fact (IsLevel N.toSubgroup S)] [Fact (IsLevel L.toSubgroup S)]
  {W : Basic} {V : Fam.Values B W} {𝔏 : Locals p} {X : Fam.Forms B W N Λ} {ν : Fam.Ch N} {ι : Λ →+* C}
  {η : Multivectors.Blocks W.N C fun v : B.PrimesAboveP N => v.K}

theorem holds (Z : Multivector C V 𝔏 X ν ι η) (hS : Wide B X.S₀ ν S) (full : Blk.Full (localToClassGroup B L S)) (le : N.toSubgroup ≤ L.toSubgroup)
    {v : B.PrimesAboveP N} (ns : (B.place v.emb).prime L ⊆ (B.place v.emb).prime N) (χ₀ : Chars (Cl L.toSubgroup S) C)
    (x : σ → Position (blk (base W ν η) (localToClassGroup B N S) (χ₀.comp (Cl.map le subset_rfl)))) (P : MvPolynomial (Bool × σ) C)
    {F} (hF : F = pPlaces p \ (B.place v.emb).prime L) {y : 𝔾 p → ℤ_[p]} (hy : IsHom N.toSubgroup S y) (ty : TrivAt N.toSubgroup F y)
    (h : ∀ ψ y' (θ : Chars (Multiplicative ℤ_[p]) C) (χ : Chars (Cl N.toSubgroup S) C), Toral L.toSubgroup S F ψ → IsHom N.toSubgroup S y' →
      TrivAt N.toSubgroup F y' → IsOfFinOrder θ → θ ≠ 1 →
      (∀ g, χ (toCl _ S g) = χ₀ (Cl.map le subset_rfl (toCl _ S g)) * ψ g * tw (y + p • y') θ g) →
      (∀ w ≠ v, blk (base W ν η) (localToClassGroup B N S) χ w = blk (base W ν η) (localToClassGroup B N S) (χ₀.comp (Cl.map le subset_rfl)) w) →
      (∀ w, Good (blk (base W ν η) (localToClassGroup B N S) χ w)) → Holds v x P (Z.z S χ (blk (base W ν η) (localToClassGroup B N S) χ)))
    (good : ∀ w, Good (blk (base W ν η) (localToClassGroup B N S) (χ₀.comp (Cl.map le subset_rfl)) w)) :
    Holds v x P (Z.z S (χ₀.comp (Cl.map le subset_rfl)) (blk (base W ν η) (localToClassGroup B N S) (χ₀.comp (Cl.map le subset_rfl)))) := by
  have : NeZero W.N := ⟨Nat.succ_ne_zero _⟩
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  have mem g : B.place g ∈ F ↔ B.pr L g ≠ B.pr L v.emb := by rw [ne_comm, Ne, B.pr_eq_iff_place_mem_prime, hF]; exact and_iff_right (B.place_mem g)
  have ne g : B.pr L g ≠ B.pr L v.emb ↔ B.pr N g ≠ v := by
    conv_rhs => rw [← v.prime_of_embedding_eq, ne_comm]
    rw [ne_comm, Ne, Ne, B.pr_eq_iff_place_mem_prime, B.pr_eq_iff_place_mem_prime]; exact not_congr ⟨(ns ·), fun ⟨a, h, e⟩ => ⟨a, le h, e⟩⟩
  have ne' (w : B.PrimesAboveP N) (n : w ≠ v) := (ne w.emb).2 (w.prime_of_embedding_eq.trans_ne n)
  obtain ⟨n, q, hq, fac⟩ := exists_torus (p := p) {g | ∃ w ≠ B.pr L v.emb, ∃ u, localToClassGroup B L S w u = g}
  let D := ((Cl.map le subset_rfl).comp (localToClassGroup B N S v)).toMonoidHom.range.topologicalClosure
  have : IsFiniteZpModule p D := .subgroup _ isClosed_closure
  have mD u : Cl.map le subset_rfl (localToClassGroup B N S v u) ∈ D := Subgroup.le_topologicalClosure _ ⟨u, rfl⟩
  have sep (l : Cl L.toSubgroup S →ₜ* Multiplicative ℚ_[p]) : ∃ l' : Tor p n →ₜ* _, ∀ g ∈ D, l' (q g) = l g := by
    obtain ⟨m, hm⟩ := full (Pi.mulSingle (B.pr L v.emb) (l.comp (localToClassGroup B L S _)))
    obtain ⟨m, rfl⟩ := fac m (by rintro _ ⟨w, n, u, rfl⟩; rw [hm, Pi.mulSingle_eq_of_ne n]; rfl)
    refine ⟨m, fun g hg => Set.EqOn.closure ?_ (m.comp q).continuous l.continuous hg⟩
    rintro _ ⟨u, rfl⟩
    exact div_eq_one.1 (triv_map le (m.comp q / l) v (fun u => div_eq_one.2 ((hm _ u).trans (by rw [Pi.mulSingle_eq_same]; rfl))) u)
  obtain ⟨ℓ, hℓ⟩ := sep (B.ellOn (toCl L.toSubgroup S))
  obtain ⟨μ, hμ⟩ := Chars.exists_char_padicLog_eq (p := p) (continuous_padicLog_char p χ₀) (padicLog_char_apply_mul p χ₀)
  obtain ⟨ψ₀, hψ, -⟩ := exists_extend (p := p) (q.comp ⟨D.subtype, continuous_subtype_val⟩) (μ.comp ⟨D.subtype, continuous_subtype_val⟩)
    fun g (hg : q g = 1) => by
      obtain ⟨k, t, -, -, ht⟩ := IsFiniteZpModule.exists_torus (p := p) (Cl L.toSubgroup S)
      refine (hμ g).2 (padicLog_eq_zero_of_isOfFinOrder (((Units.coeHom C).comp χ₀.toMonoidHom).isOfFinOrder ((ht g).2 (funext fun i => Subtype.ext ?_))))
      obtain ⟨l, hl⟩ := sep (.comp ⟨PadicInt.Coe.ringHom.toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩ ((IsFiniteZpModule.coord i).comp t))
      exact (hl g g.2).symm.trans ((congrArg l hg).trans (map_one l))
  obtain ⟨Y, hY⟩ := Cl.exists_lift (K := N.toSubgroup) (S := S) (A := Multiplicative ℤ_[p])
    (fun a n => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) n)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩)
    ⟨.mk' (fun g => .ofAdd (y g)) fun a b => hy.add _ a.2 _ b.2, hy.cont.restrict⟩ fun w hw g hg => hy.unr w hw g hg g.2
  replace hY g : Y (toCl _ S g) = .ofAdd (y g) := hY g
  have tq w (n : w ≠ v) := triv_map le q w fun u => hq _ ⟨_, ne' w n, u, rfl⟩
  have tY w (n : w ≠ v) u : Y (localToClassGroup B N S w u) = 1 := by
    obtain ⟨g, m, e⟩ := exists_locs_eq_toCl (S := S) w u
    rw [e, hY, ty _ ((mem _).2 (ne' w n)) g m g.2]; rfl
  refine holds_of_cone (w := W.top) (q := q.comp (Cl.map le subset_rfl)) (E := Fam.edge B N S) (ψ₀ := ψ₀⁻¹) (by have := B.seven_le; omega)
    (Z.analytic S hS) (Z.far S hS) hS.full good (fun i j e => ?_) (fun i σ => ?_) tq ⟨B.sign v.emb, fun u h => ?_⟩ ℓ (fun u => ?_)
    (fun σ => ?_) Y tY ?_
  · by_contra n
    obtain ⟨u, h⟩ := Z.distinct v n
    rw [show η v i = η v j from mul_right_cancel (mul_right_cancel e), sub_self] at h
    exact not_isUnit_zero h
  · obtain ⟨m, m0, hm⟩ := (Z.hasΘ S hS).1.fix.fin.exists_pow_eq_one
    have o : IsOfFinOrder (Blk.push (Blk.cp p C) (Blk.isHom_scalarMap p C).cont (B.comp v.emb ν)) := isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, ext_val fun u => by
      simpa [B.comp_apply] using congrArg (fun f : Fam.Ch N => Blk.cp p C (f (B.loc N v.emb (art _ u)))) hm⟩
    have e : wt ⇑(∏ σ : Emb p v.K, Blk.emb C σ) σ = 1 := by
      have := wt_prod_char (A := C) (fun _ => 1) σ
      simp only [zpow_one, Int.cast_one] at this; exact this
    rw [base, wt_mul, wt_mul, wt_of_finOrder _ o, wt_pow, e, wt_of_smooth (by simpa only [map_one] using (Z.smooth v i).eventually_eq 1)]; ring
  · have := LocalCharacterWeights.ultra p v.K
    have h := Pow.norm_of_sub_one h
    exact ⟨(Fam.Scal.site B (toCl N.toSubgroup S) v.emb).mem u h, (Fam.Scal.ell_comp B _ _ u h).trans (by simp [Vec.logNorm, Units.smul_def])⟩
  · refine (hℓ _ (mD u)).trans ?_
    obtain ⟨g, -, e⟩ := exists_locs_eq_toCl (S := S) v u
    rw [e, B.edge_ℓ, Base.HasEll.ellOn_apply, ← cl_coe, Cl.map_cl _ _ g.2, cl_of_mem (le g.2), Base.HasEll.ellOn_apply]
  · have (g) (m : g ∈ D) : ArtinSoluble.P.padicLogarithm ((χ₀ g : C) / ψ₀ (q g)) = 0 := by
      rw [show ψ₀ (q g) = μ g from DFunLike.congr_fun hψ ⟨g, m⟩, (HasLog.of_compact p χ₀ g).padicLog_div (.of_compact p μ g), (hμ g).1, sub_self]
    exact wt_eq_of_units _ (fun _ => 0) fun u _ => by simpa [div_eq_mul_inv] using this _ (mD u)
  rintro ψ θ y' _ t fin n rfl
  refine h _ _ θ _ ⟨_, inferInstance, _, ψ, isHom_cl q, fun w hw g hg _ => ?_, rfl⟩ (isHom_cl y') (fun w hw g hg _ => ?_) fin n (fun g => ?_)
    fun w n => funext fun i => ext_val fun u => ?_
  · obtain ⟨a, -, rfl⟩ := B.exists_place (hF ▸ hw).1
    exact map_cl_eq_one_of_trivial_on_locs q (fun u => hq _ ⟨_, (mem a).1 hw, u, rfl⟩) hg
  · obtain ⟨a, -, rfl⟩ := B.exists_place (hF ▸ hw).1
    exact map_cl_eq_one_of_trivial_on_locs y' (t _ ((ne a).1 ((mem a).1 hw))) hg
  · simp [tw, hY, -nsmul_eq_mul, ofAdd_nsmul, ← Cl.map_cl le (subset_refl S) g.2]
  · simp [tq w n, tY w n, t w n]

end ArtinSoluble.L.Purity₂.BoundaryIdentity
