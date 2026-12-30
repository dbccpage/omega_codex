import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.AbstractSheaf
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCohomology
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open Filter Topology Function _root_.ArtinAllFields.Ch SmoothCohomology
open Sh (IsSmoothRep)
open ArtinSoluble.Z.K (cob_map map_cob)
variable {p q k : ℕ} {R Q N A V F ι : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [CommGroup A] {ν : AddChar N Q} {X Y : Rep.{0} R Q}
  [TopologicalSpace V] [MulAction Q V] [Fintype ι] [AddCommGroup F] {α : A →* Q} {a b : ι → A} {χ ψ : ι → Rˣ} {y : ι → R}

variable (q ν α a b) in
structure IsDil : Prop where
  cen : ∀ a g, ∃ t, α a * g = g * α a * ν t
  dil : ∀ i t t', ν t' = α (b i) * ν t * (α (b i))⁻¹ → ν (q • (t' - t) + t) = α (a i) * ν t * (α (a i))⁻¹
  cpt : ∃ (U : Subgroup Q) (c : ℕ → A), IsCompact (U : Set Q) ∧ (∀ i, α (a i) ∈ U ∧ α (b i) ∈ U) ∧ ∀ t, ∀ᶠ n in atTop, α (c n) * ν t * (α (c n))⁻¹ ∈ U

theorem exists_rep {R' : Type} [CommRing R'] [Module R' F] {f : R →+* R'} (sf : Surjective f) (π : X →ₛₗ[f] F) (su : Surjective π) (st : ∀ g x, π x = 0 → π (X.ρ g x) = 0) :
    ∃ ρ : Representation R' Q F, ∀ g x, ρ g (π x) = π (X.ρ g x) := by
  obtain ⟨r, e⟩ : ∃ r : Q → F → F, ∀ g x, r g (π x) = π (X.ρ g x) := ⟨fun g y => π (X.ρ g (surjInv su y)), fun g x => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact st _ _ (by rw [map_sub, surjInv_eq su, sub_self])⟩
  exact ⟨⟨⟨fun g => ⟨⟨r g, su.forall₂.2 fun _ _ => by simp only [← map_add, e]⟩, sf.forall.2 fun _ => su.forall.2 fun _ => by simp only [RingHom.id_apply, ← π.map_smulₛₗ, e, map_smul]⟩,
    LinearMap.ext (su.forall.2 (by simp [e]))⟩, fun _ _ => LinearMap.ext (su.forall.2 (by simp [e]))⟩, e⟩

variable (h : IsRad p ν) (q0 : q ≠ 0) (pw : ∃ e, p ^ e = q) (dl : IsDil q ν α a b) {𝒦 : Set (Submodule R X)} (sh : IsSheaf X.ρ 𝒦) (sm : IsSmoothRep X) (l : IsLevi ν Y)
  (hy : ∀ i v, Y.ρ (α (a i)) v = y i • v)
  (fix : ∀ k ∈ 𝒦, ∃ i, (∃ t, ∀ x, X.ρ (ν t * α (a i)) x - (χ i).1 • x ∈ k) ∧ ∃ t, ∀ x, X.ρ (ν t * α (b i)) x - (ψ i).1 • x ∈ k)
  (j : C(Q, V)) (r : C(V, Q)) (hj : ∀ (g : Q) v, j (g • v) = g • j v) (hr : ∀ (g : Q) v, r (g • v) = g • r v)
  {φ : X → List V → Y} (c : IsCoch (k + 1) X Y φ) (cl : ∀ x s, cob (φ x) s = 0)
include h q0 pw dl sh sm l hy fix hj hr c cl

theorem kill_free [Module.Projective R X] (hq : (q : R) = 0) (sep : ∀ x, (∀ k ∈ 𝒦, x ∈ k) → x = 0) : IsBd k X Y fun x s => (∏ i, (y i - χ i)) ^ (k + 1) • φ x s := by
  have := h.group
  have sc (D : R) : IsCoch (k + 1) X Y fun x s => D • φ x s := ⟨by simp [c.add], fun _ _ _ => by rw [c.smul, smul_comm], by simp [c.nil], fun x s n => by simp [c.len x s n],
    fun x T _ l => (c.lc x T l).comp (D • ·), by simp [c.eqv]⟩
  refine (sc _).isBd_of_frames (by simp [ArtinSoluble.Z.K.cob_smul, cl]) j r hj hr ?_
  obtain ⟨θ, u, hu⟩ : ∃ (θ : MonoidAlgebra R A →ₐ[R] MonoidAlgebra R Q) (u : ι → _), ∀ i, θ (u i) = MonoidAlgebra.of R Q (α (a i)) - algebraMap R _ (χ i) :=
    ⟨MonoidAlgebra.mapDomainAlgHom R R α, fun i => MonoidAlgebra.of R A (a i) - algebraMap R _ (χ i), fun i => by rw [map_sub, AlgHom.commutes]; simp⟩
  have onY (s : Finset ι) : Y.ρ.asAlgebraHom (θ (∏ i ∈ s, u i)) = algebraMap R _ (∏ i ∈ s, (y i - χ i)) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s n ih =>
      simp only [Finset.prod_insert n, map_mul, ih, hu, map_sub, AlgHom.commutes, Representation.asAlgebraHom_of]
      congr 2; exact LinearMap.ext (hy i)
  have dz (z w) : (h.act X).asAlgebraHom z (d w) = d ((h.act X).asAlgebraHom z w) := by
    induction z using MonoidAlgebra.induction_on
    · rw [Representation.asAlgebraHom_of]; exact (((h.isMap _).isHom valid valid).comm w).symm
    · rename_i a b; simp only [map_add, LinearMap.add_apply, a, b]
    · rename_i a; simp only [map_smul, LinearMap.smul_apply, a]; exact (map_smul (Sys.desc _ fun s a => cob ((sys ν X).of · a) s) _ _).symm
  have := h.kill (pw.imp fun e k => by rw [← Nat.cast_pow, k, hq]) sm l (c.frames j hj) (fun x s => (cob_map ..).symm.trans (cl x _)) (z := θ (∏ i, u i))
    (((centre R ν).comap θ).prod_mem fun i _ => show θ _ ∈ centre R ν from hu i ▸ sub_mem (Algebra.subset_adjoin ⟨_, dl.cen _, rfl⟩) (algebraMap_mem _ _)) fun w z => by
      obtain ⟨U, c, cp, mem, all⟩ := dl.cpt
      obtain ⟨D, hD⟩ : ∃ D : Submodule R (sys ν X).Ch, ∀ w, D.mkQ w = 0 ↔ ∃ w', d w' = w :=
        ⟨LinearMap.range ((sys ν X).desc fun s a => cob ((sys ν X).of · a) s), fun _ => Submodule.Quotient.mk_eq_zero _⟩
      refine (hD _).1 (sh.kills h (L := D.mkQ ∘ₗ (h.act X).asAlgebraHom (θ (∏ i, u i))) (a := fun i => α (a i)) (b := fun i => α (b i)) q0 hq
        (fun i => ⟨fun t => h.inj ((h.ν_conj _ _).trans (dl.dil i t _ (h.ν_conj _ _)).symm), D.mkQ ∘ₗ (h.act X).asAlgebraHom (θ (∏ j ∈ Finset.univ.erase i, u j)),
          fun w => (hD _).2 ⟨_, (dz _ w).symm⟩, fun w => ?_⟩) sep (fun n => U.comap (MulAut.conj (α (c n))).toMonoidHom) (fun n x => ?_) all (fun n i => ?_)
        (fun _ => dl.cen _) (fun _ => dl.cen _) fix z)
      · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, hu, map_sub, AlgHom.commutes, Representation.asAlgebraHom_of, ← map_smul, ← map_sub]; rfl
      · let _ : TopologicalSpace X := ⊥
        have : DiscreteTopology X := ⟨rfl⟩
        refine ((((Homeomorph.mulLeft (α (c n))).trans (.mulRight (α (c n))⁻¹)).isCompact_preimage.2 cp).image
          ((IsLocallyConstant.iff_eventually_eq (X.ρ · x)).2 fun g => ?_).continuous).finite_of_discrete
        exact (((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually (sm x)).mono fun _ e => by simpa using congrArg (X.ρ g) e
      · simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv, ← map_mul, mul_inv_cancel_comm] using mem i
  rwa [map_pow, onY, ← map_pow] at this

theorem kill_mod [Module R F] [Module.Free R F] (res : X →ₗ[R] F) (su : Surjective res) (ker : ∀ x, (∀ k ∈ 𝒦, x ∈ k) ↔ ∃ v, res x = (q : R) • v)
    (hq : ∀ v : Y, (q : R) • v = 0) (van : ∀ x, res x = 0 → ∀ s, φ x s = 0) :
    ∃ β, IsCoch k X Y β ∧ (∀ x, res x = 0 → ∀ s, β x s = 0) ∧ ∀ x s, (∏ i, (y i - χ i)) ^ (k + 1) • φ x s = cob (β x) s := by
  obtain ⟨S, _, _, f, sf, kf, fy⟩ : ∃ (S : Type) (_ : CommRing S) (_ : Module S Y) (f : R →+* S), Surjective f ∧ (∀ x, f x = 0 ↔ (q : R) ∣ x) ∧ ∀ x (v : Y), f x • v = x • v :=
    ⟨_, _, Module.IsTorsionBy.module hq, Ideal.Quotient.mk (.span {(q : R)}), Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_dvd _, fun _ _ => rfl⟩
  obtain ⟨I, π, sπ, kπ⟩ : ∃ (I : Type) (π : X →ₛₗ[f] I →₀ S), Surjective π ∧ ∀ x, π x = 0 ↔ ∀ k ∈ 𝒦, x ∈ k := by
    obtain ⟨I, e⟩ := Module.Free.exists_basis R F
    refine ⟨I, (Finsupp.mapRange.linearMap f.toSemilinearMap).comp (e.repr.toLinearMap ∘ₗ res), (Finsupp.mapRange_surjective _ f.map_zero sf).comp (e.repr.surjective.comp su),
      fun x => .trans (Finsupp.ext_iff.trans (forall_congr' fun i => kf (e.repr (res x) i))) (.trans ⟨fun z => ?_, fun ⟨v, z⟩ => by simp [z]⟩ (ker x).symm)⟩
    choose u z using z
    exact ⟨∑ i ∈ (e.repr (res x)).support, u i • e i, by simp only [Finset.smul_sum, smul_smul, ← z]; exact (e.linearCombination_repr _).symm⟩
  have : RingHomSurjective f := ⟨sf⟩
  obtain ⟨ρ, eρ⟩ := exists_rep sf π sπ fun g x z => (kπ _).2 fun k m => (kπ x).1 z _ (sh.move g k m)
  obtain ⟨σ, eσ : ∀ g v, σ g v = Y.ρ g v⟩ := exists_rep (X := Y) (F := Y) sf ⟨.id _, fun _ _ => (fy ..).symm⟩ surjective_id fun g x (z : x = 0) => by simp [z]
  have mm {k} (m : k ∈ 𝒦) (x) : π x ∈ k.map π ↔ x ∈ k := SetLike.ext_iff.1 (Submodule.comap_map_eq_self fun x z => (kπ x).1 z k m) x
  obtain ⟨Φ, eΦ⟩ : ∃ Φ : (I →₀ S) → List V → Y, ∀ x, Φ (π x) = φ x := ⟨fun v => φ (surjInv sπ v), fun x => funext fun s => by
    obtain ⟨v, e⟩ := su.exists.1 ((ker (surjInv sπ (π x) - x)).1 ((kπ _).1 (by rw [map_sub, surjInv_eq sπ, sub_self])))
    beta_reduce
    rw [← sub_add_cancel (surjInv sπ (π x)) x, ← sub_add_cancel (_ - x) ((q : R) • v), c.add, c.add, c.smul, hq, van _ (by rw [map_sub, e, map_smul, sub_self])]; simp⟩
  obtain ⟨β, cβ, e⟩ := kill_free (R := S) (X := .of ρ) (Y := .of σ) (𝒦 := Submodule.map π '' 𝒦) (y := fun i => f (y i)) (χ := fun i => (χ i).map f) (ψ := fun i => (ψ i).map f)
    (k := k) (φ := Φ) h q0 pw dl
    ⟨fun g => Set.forall_mem_image.2 fun k m => ⟨_, sh.move g k m, Submodule.ext (sπ.forall.2 fun x => (mm (sh.move g k m) x).trans ((mm m _).symm.trans (by rw [← eρ]; rfl)))⟩,
      sπ.forall₂.2 fun x v => (sh.cut x v).elim fun z e => ⟨π z, Set.forall_mem_image.2 fun k m => by simpa only [map_sub, apply_ite π, map_zero, mm m v] using (mm m _).2 (e k m)⟩,
      sπ.comp_left.forall.2 fun x => by simpa +contextual only [Set.forall_mem_image, comp_apply, mm] using sh.compact x⟩
    (sπ.forall.2 fun x => (sm x).mono fun g e => (eρ g x).trans (congrArg π e)) ⟨fun v => (l.sm v).mono fun g => (eσ g v).trans, fun t v => (eσ _ v).trans (l.triv t v)⟩
    (fun i v => (eσ _ v).trans ((hy i v).trans (fy ..).symm))
    (Set.forall_mem_image.2 fun k m => (fix k m).imp fun i => by
      refine And.imp ?_ ?_ <;> exact Exists.imp fun t e => sπ.forall.2 fun x => ⟨_, e x, by rw [map_sub, ← eρ, π.map_smulₛₗ]; rfl⟩) j r hj hr
    ⟨sπ.forall₂.2 (by simpa only [← map_add, eΦ] using c.add), sf.forall.2 fun a => sπ.forall.2 (by simpa only [← π.map_smulₛₗ, eΦ, fy] using c.smul a),
      sπ.forall.2 fun x => eΦ x ▸ c.nil x, sπ.forall.2 fun x => eΦ x ▸ c.len x, sπ.forall.2 fun x => eΦ x ▸ c.lc x, fun g => sπ.forall.2 (by simpa only [eρ, eσ, eΦ] using c.eqv g)⟩
    (sπ.forall.2 fun x => eΦ x ▸ cl x) (by simpa using (kf q).2 dvd_rfl) (sπ.forall.2 fun x z => (kπ x).2 fun k m => (mm m x).1 (z _ ⟨k, m, rfl⟩))
  refine ⟨fun x => β (π x), ⟨by simp [cβ.add], by simp [cβ.smul, fy], fun _ => cβ.nil _, fun _ => cβ.len _, fun _ => cβ.lc _, fun g x s => by rw [← eρ, ← eσ]; exact cβ.eqv ..⟩,
    fun x z s => ?_, fun x s => .trans (by simp [← fy, eΦ]) (e _ s)⟩
  simpa [(kπ x).2 ((ker x).2 ⟨0, by simpa⟩)] using cβ.smul 0 0 s

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
