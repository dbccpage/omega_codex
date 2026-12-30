import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Twists
namespace ArtinSoluble.L.Rep.Patch
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R R' ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  {S : Lev D.K}

theorem free {g : ι → D.GK} (h : AreTame S fun i => (g i : 𝔾 p)) : IsFreeFamily p fun i => toTorus D.K.toSubgroup S.S (g i) := fun i => by
  obtain ⟨a, -, h⟩ := h i
  exact ⟨Torus.lift a, by simpa only [Torus.lift_toTorus, cl_coe] using h⟩

theorem tame_comp {σ : Type} {g : ι → 𝔾 p} (h : AreTame S g) {g' : σ → 𝔾 p} (e : σ → ι) (he : Function.Injective e)
    (eq : ∀ i, g' i = g (e i)) : AreTame S g' := fun i => by
  obtain ⟨a, h0, h1, h2⟩ := h (e i)
  exact ⟨a, h0, eq i ▸ h1, fun j hj => eq j ▸ h2 _ (he.ne hj)⟩

theorem apply_at (x : 𝔸 D.B Λ S →+* R) (g : D.GK) (P : Λ[X]) :
    x (at' D.B S g P) = P.eval₂ (x.comp (algebraMap Λ _)) (x (univ D.B Λ S g)) := hom_eval₂ ..

theorem deform [Finite ι] {g : ι → D.GK} (h : AreTame S fun i => (g i : 𝔾 p)) (x : 𝔸 D.B Λ S →+* R) (b : ι → PowerSeries R)
    (hb : ∀ i, PowerSeries.constantCoeff (b i) = 0) :
    ∃ F : 𝔸 D.B Λ S →+* PowerSeries R, (∀ r, PowerSeries.constantCoeff (F r) = x r) ∧
      (∀ a, F (algebraMap Λ _ a) = PowerSeries.C (x (algebraMap Λ _ a))) ∧
      ∀ i, F (univ D.B Λ S (g i)) = PowerSeries.C (x (univ D.B Λ S (g i))) * (1 + b i) := Lead.exists_deformation (free h) x b hb

theorem map_kuriharaNumber_eq_zero [Fintype ι] [DecidableEq ι] [IsLocalRing R] {θ : Sys D Λ} {τ φ δ P} (hv : θ.Vanishes τ φ δ P) {w}
    (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K) (hwS : w ∈ S.S) {x : 𝔸 D.B Λ S →+* R} {Q : ι → Marked p} (t : θ.Through x Q) {d}
    (hd : θ.IsKurihara₂ x Q d) (f : R →+* R') (h1 : x (algebraMap Λ _ δ) * x (univ D.B Λ S τ) = 1)
    (h2 : f (x (at' D.B S φ (P.comp (C (D.branch Λ θ.b φ : Λ) * X)))) = 0) : f (d .univ) = 0 := by
  have hT : D.IsGoodModulus (Lead.plus S Q).S := ArtinSoluble.R.Nine.goodModulus_union t.level (System.isPrimeSet_iUnion _) fun v hv =>
    (Set.mem_iUnion.1 hv).elim fun i => ArtinSoluble.R.Nine.good_prime (t.good i) (t.deep i).deep v
  let q : Option ι → Marked p := (·.elim ⟨w, τ, φ⟩ Q)
  have hq : ∀ o, (q o).IsDeep D.K := by rintro (_ | i); exacts [hw, t.deep i]
  obtain ⟨T, le, hg, -, ht, hu⟩ := exists_tame (Q := q) x hT Lead.le_plus ⟨hq, fun o => (hq o).moving.not_mem_pPlaces, by
    rintro (_ | i) (_ | j) h hh e
    · rfl
    · exact (t.not_mem j ((show h • w = (Q j).w from e) ▸ S.level.stable h hh _ hwS)).elim
    · exact (t.not_mem i ((S.level.stable.smul_mem_iff hh).mp ((show h • (Q i).w = w from e) ▸ hwS))).elim
    · rw [t.inj i j h hh e]⟩ (by rintro (_ | i); exacts [.inl hwS, Lead.mem_plus i]) S.level.toIsPrimeSet
  have k : S.S ⊆ T.S := Lead.le_plus.trans le
  have unit : IsUnit (x (θ.eul S (T.S \ (S.S ∪ primes D.K Q)))) := by
    have mul : ∀ a b, IsUnit (x a) → IsUnit (x b) → IsUnit (x (a * b)) := fun a b h h' => by rw [map_mul]; exact h.mul h'
    refine finprod_induction (fun a => IsUnit (x a)) (isUnit_one.map x) mul fun v =>
      finprod_induction (fun a => IsUnit (x a)) (isUnit_one.map x) mul fun m => ?_
    have fr : v.out.IsFrob D.K _ := Classical.epsilon_spec ⟨_, D.isFrob_someFrob D.K le_rfl v.out⟩
    have np : v.out ∉ pPlaces p := fun h => m.2 (.inl (S.level.pPlaces_subset h))
    refine ((hu _ m).2 _ (by rw [inK_of_mem fr.mem]; exact fr)).2 _ ?_
    simpa [coeff_zero_eq_eval_zero, -ArtinSoluble.R.Setting.map_branch] using θ.normRel.coeff_zero _ (fun h => m.2 (.inl (t.level.R_subset h))) (hg.good _ m.1 np) (hg.deep _ m.1 np)
  have ex := (hd T k hg fun i => le (Lead.mem_plus i)).map f
  have ya : ∀ a, f.comp (x.comp (lower D.B k)) (algebraMap Λ _ a) = f (x (algebraMap Λ _ a)) := fun a =>
    congrArg (f ∘ x) (Fix.push_algebraMap ..)
  have yu : ∀ g, f.comp (x.comp (lower D.B k)) (univ D.B Λ T g) = f (x (univ D.B Λ S g)) := fun a =>
    congrArg (f ∘ x) (Fix.push_univ ..)
  generalize f.comp (x.comp (lower D.B k)) = y at ex ya yu
  obtain ⟨F, F0, Fa, Fu⟩ := deform (g := Sum.elim (fun o => inK D.K.toSubgroup (q o).τ) fun o => inK D.K.toSubgroup (q o).φ)
    (tame_comp ht id Function.injective_id (by
      rintro (o | o)
      exacts [congrArg Subtype.val (inK_of_mem (hq o).isTau.1.2), congrArg Subtype.val (inK_of_mem (hq o).isFrob.mem)])) y
    (Sum.elim (·.elim 0 fun _ => .X) 0) (by rintro ((_ | _) | _) <;> simp)
  simp only [Sum.forall, Option.forall, Sum.elim_inl, Sum.elim_inr, Option.elim, q, inK_coe, yu, ya, Pi.zero_apply, add_zero, mul_one] at Fu Fa
  have z : F (θ.Θ T) = 0 := by
    refine (Ideal.span_le (I := RingHom.ker F)).2 ?_ (hv T hg (tame_comp ht ![.inl none, .inr none]
      (by intro i j; fin_cases i <;> fin_cases j <;> simp) fun i => by fin_cases i <;> rfl))
    rintro _ (rfl | rfl) <;> refine RingHom.mem_ker.2 ?_
    · rw [F.map_sub, F.map_mul, F.map_one, Fa, Fu.1.1, ← map_mul, ← map_mul, h1]; simp
    · rw [← PowerSeries.C.map_zero, ← h2, apply_at, apply_at, hom_eval₂, hom_eval₂, Fu.2.1]
      congr 1; exact RingHom.ext Fa
  have := (ex.lead F F0 (x := fun i => if i ∈ Finset.univ then 1 else 0) (y := fun i => if i ∈ Finset.univ then 0 else 1)
    (fun i => ⟨1, by
      have : toCl D.K.toSubgroup S.S (inK D.K (Q i).τ) = 1 := by
        rw [← cl_coe, inK_of_mem (t.deep i).isTau.1.2]; exact cl_eq_one_of_mem_I (t.not_mem i) (t.deep i).isTau.1.1
      have : univ D.B Λ S (inK D.K (Q i).τ) = 1 := by
        change (S.edge D.B).univ Λ (Torus.ofCl _ _ (toCl _ _ _)) = 1
        rw [this, map_one, map_one]
      rw [F.map_sub, F.map_one, Fu.1.2, this, Units.val_one, x.map_one]; simp, by simp⟩)
    (fun i => ⟨0, by
      rw [F.map_sub, F.map_one, Fu.2.2, show x _ = 1 from congrArg Units.val (t.through i)]; simp, by simp⟩)).coeff
  rw [Expansion.form_indicator, z, map_zero, map_mul] at this
  exact (unit.map f).mul_right_eq_zero.1 this.symm

end ArtinSoluble.L.Rep.Patch
