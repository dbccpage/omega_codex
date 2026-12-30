import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.BoundaryLeadingForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Theta
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Site
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
open Expansion (form)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q) [NormedAlgebra ℚ_[p] C] {κ G G' : Type} [Fintype κ] [DecidableEq κ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E : Edge p G}

variable {L N : LimitField p} [D.B.Over L.toSubgroup]

theorem z_arc (ok : P.Ok L.toSubgroup) (l : N ≤ L) (U) [lv : Fact (IsLevel L.toSubgroup U)] (sub : D.pR ⊆ U) (w : P.Wide L.toSubgroup U) (t) :
    ∃ g, ∀ᶠ χ₀ in (Fam.edge D.B L U).near C, (∀ v, D.basic.P p (χ₀.comp (Multivectors.localToClassGroup D.B L U v)) ≠ 0) → ∀ χ x, Mod.IsTwistOnBranch D χ false χ₀ → Stab P N t χ x →
      ∃ c : C, c ≠ 0 ∧ ∀ (y : 𝔾 p → ℤ_[p]) π, Tame π → (∀ g : L.toSubgroup, .ofAdd (y g) = π (toCl _ U g)) → ∀ ξ : Crys.Disc p C,
        P.z L.toSubgroup U (χ * tw y ξ) x = c * ξ (π g) * (Fam.edge D.B L U).val ι (P.Θ ok false U t) (χ₀ * ξ.comp π) := by
  have wide : Multivectors.Wide D.B (P.lim ok).forms.S₀ (Fam.Ch.res (Fam.br D false) (P.le ok)) U := P.wide ok lv.1 sub w
  obtain ⟨U', _, _, le, prim⟩ := P.exists_primitive ok sub
  obtain ⟨σ, -, h⟩ := (P.mv ok false).boundary (wide.mono le) fun t => (prim false t).1
  replace h := (h U le wide).2
  refine ⟨toCl _ U (cond t 1 (P.mv ok false).y), ?_⟩
  filter_upwards [h, near_tame h, eventually_all.2 fun v => Multivectors.eventually_good (C := C)
    (β := Multivectors.base D.basic (Fam.Ch.res (Fam.br D false) (P.le ok)) (P.η L)) (loc := Multivectors.localToClassGroup D.B L U) (Multivectors.isLocal_edge_locs v)] with χ₀ h₀ h good nz χ x is st
  obtain ⟨a, e⟩ := st L l (P.le ok) _ (P.isBlk_blk ok is)
  have n := Finset.prod_ne_zero_iff.1 (h₀.1.trans_ne ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun v _ => nz v))) t (Finset.mem_univ _)
  refine ⟨_, mul_ne_zero (mul_ne_zero a.ne_zero n) (χ₀ (toCl _ U (cond t 1 (P.mv ok false).y))).ne_zero, fun y π tm hy ξ => ?_⟩
  have b : P.blk ok false (χ₀ * ξ.comp π) = P.blk ok false χ₀ := by
    ext v i u; simp [Multivectors.blk, Blk.twist_apply, tm.locs D]
  have c (v) : (χ₀ * ξ.comp π).comp (Multivectors.localToClassGroup D.B L U v) = χ₀.comp (Multivectors.localToClassGroup D.B L U v) := by ext u; simp [tm.locs D]
  change ∀ v, Multivectors.Good (P.blk ok false χ₀ v) at good
  rw [← b] at e good
  rw [P.z_eq ok (is.mul (ψ₀ := ξ.comp π) fun g => congrArg ξ (hy g)), Mod.Point.form, if_pos good,
    e _ (((P.mv ok false).analytic U wide).alt _ _)]
  erw [(h π (tm.units D) ξ).2 t]
  simp only [c]; simp [Mod.Point.Θ]; ring

variable {γ : Cl D.K.toSubgroup T.S →ₜ* G} (hγ : (Fam.edge D.B D.K T.S).IsHom E γ) (one : ∀ q ∈ Q, γ (cl D.K T.S q.φ) = 1)
  (χ₁ : Chars (Cl D.K.toSubgroup T.S) C) {W : κ → PlaceAboveAuxiliaryPrime D} {π : κ → Q}

variable (L N γ W) in
structure ShowsNear (d : Bool → Finset κ → E.𝔸 O.WW) : Prop where
  isOver : ∀ t J, (d t J).IsOver
  shows : ∀ᶠ θ in E.near C, IsNonzeroOverAllFields (χ₁ * θ.comp γ) → ∀ x : Bool → _, (∀ t, Stab P N t (⇑(χ₁ * θ.comp γ) ∘ cl D.K.toSubgroup T.S) (x t)) →
    (site P T s).Shows L.toSubgroup (⇑(χ₁ * θ.comp γ) ∘ cl D.K.toSubgroup T.S) (fun i => mk (W i)) x fun t J => E.val ι (d t J) θ

include one in
theorem showsNear (gv : Gives T Q N) (l : N ≤ L) (ok : P.Ok L.toSubgroup) (w : P.Wide L.toSubgroup T.S) (o : Above D.K L (lnK Q) W π)
    {d : Bool → Finset κ → E.𝔸 O.WW}
    (ex : ∀ t (U : KuriharaNumbers.KuriharaLevel L) (sub : T.S ⊆ U.S), U.S = T.S ∪ ⋃ i, (W i).w.prime L → letI F := Fam.edge D.B L U.S
      ∃ (Θ : F.𝔸 O.WW) (c : _), Θ.IsOver ∧ (∀ᶠ χ in F.near C, F.val ι Θ χ = F.val ι (P.Θ ok false U.S t) (χ₁.comp (Cl.map (P.le ok) sub) * χ)) ∧
        (Θ = form c (fun i => (F.univ O.WW (cl L U.S ((W i).mark L).τ)).1 - 1) fun i => 1 - F.univ O.WW (cl L U.S ((W i).mark L).φ)) ∧
        ∀ J, d t J = (∏ i ∈ Jᶜ, ArtinSoluble.G.deg D.K L (W i).w : ℕ) * Edge.map hγ (.id _) (Fam.down D.B (P.le ok) sub (.id _) (c J))) :
    ShowsNear P s L N γ χ₁ W d := by
  have le := P.le ok; have hι := (P.mv ok false).point
  suffices h : ∀ t, (∀ J, (d t J).IsOver) ∧ ∀ᶠ θ in E.near C, IsNonzeroOverAllFields (χ₁ * θ.comp γ) → ∀ x, Stab P N t (⇑(χ₁ * θ.comp γ) ∘ cl D.K.toSubgroup T.S) x →
      ∃ c : C, c ≠ 0 ∧ (site P T s).IsLead L.toSubgroup (⇑(χ₁ * θ.comp γ) ∘ cl D.K.toSubgroup T.S) (fun i => mk (W i)) x (c • fun J => E.val ι (d t J) θ) from
    ⟨fun t => (h t).1, (eventually_all.2 fun t => (h t).2).mono fun θ h nz x st => ⟨reps P s le o, fun t => h t nz _ (st t)⟩⟩
  intro t
  obtain ⟨U, hU⟩ : ∃ U : KuriharaNumbers.KuriharaLevel L, U.S = T.S ∪ ⋃ i, (W i).w.prime L := ⟨KuriharaNumbers.BoundaryExpansions.add (T.lv.res le) fun i => (W i).mark L, rfl⟩
  have eT := (T_eq P s le o).trans hU.symm
  have sub : T.S ⊆ U.S := hU ▸ Set.subset_union_left
  have deep (i) := (W i).isDeep_mark le (by have := gv.unram _ ((W i).notMem T); exact le_trans this l)
  have hm := Fam.isHom_map D.B le sub
  have kτ (i) : γ (Cl.map (K := D.K.toSubgroup) le sub (cl L U.S ((W i).mark L).τ)) = 1 := by
    have m := (deep i).isTau.1
    rw [Cl.map_cl _ _ m.2, cl_of_mem (K := D.K.toSubgroup) (le m.2), toCl_inertia ((W i).notMem T) (by exact m.1), map_one]
  have kφ (i) : γ (Cl.map (K := D.K.toSubgroup) le sub (cl L U.S ((W i).mark L).φ)) = 1 := by
    rw [Cl.map_cl _ _ (deep i).isFrob.1]
    erw [System.cl_conj (W i).2.2, SliceEulerFactors.cl_pow' (W i).1.isDeep.isFrob.1, map_pow, one _ (o.fst i ▸ (π i).2), one_pow]
  obtain ⟨Θ, c, ov, val, e, hd⟩ := ex t U sub hU
  obtain ⟨c', rfl, hc⟩ := exists_over _ (fun k => by
    obtain ⟨a, x, y, z⟩ := (isTame gv l le o hU).coord k
    exact ⟨a, by cases k <;> exact x, fun j n => by cases j <;> exact y _ n, Tame.units D z⟩) ov e
    ((Edge.map hγ (.id _)).comp (Fam.down D.B le sub (.id _))) (fun i => by simp [-Cl.map_cl, kτ]) fun i => by simp [-Cl.map_cl, kφ]
  choose oc ec using hc
  simp only [RingHom.comp_apply] at ec
  simp only [← ec, ← map_natCast (algebraMap (Iwasawa O.WW G) (E.𝔸 O.WW))] at hd
  have o₁ (J) := Edge.isOver_map (.id _) hm (oc J); have o₂ (J) := Edge.isOver_map (.id _) hγ (o₁ J)
  refine ⟨fun J => hd J ▸ (Bdry.isOver_algebraMap _).mul (o₂ J), ?_⟩
  have td := (hm.tendsto (C := C)).comp (hγ.tendsto (C := C))
  have vd : ∀ J, ∀ᶠ θ in E.near C, E.val ι (d t J) θ = (∏ i ∈ Jᶜ, ArtinSoluble.G.deg D.K L (W i).w : ℕ) *
      (Fam.edge D.B L U.S).val ι (c' J) ((θ.comp γ).comp (Cl.map le sub)) := fun J => by
    rw [hd]; generalize ∏ i ∈ Jᶜ, ArtinSoluble.G.deg D.K L (W i).w = n
    filter_upwards [E.val_mul hι (Bdry.isOver_algebraMap (n : Iwasawa O.WW G)) (o₂ J), E.val_algebraMap hι, Edge.val_map _ hι hγ (.id _) (o₁ J),
      (hγ.tendsto (C := C)).eventually (Edge.val_map _ hι hm (.id _) (oc J))] with θ a b c e
    exact a.trans (congrArg₂ _ ((b _).trans (map_natCast (hι.evHom θ) n)) (c.trans e))
  obtain ⟨g, z⟩ := z_arc P ok l U.S ((Set.union_subset T.lv.level.pPlaces_subset T.R_subset).trans sub) (P.wide_mono w ok ok le_rfl sub) t
  filter_upwards [eventually_all.2 vd, td.eventually ((Edge.tendsto_mul _ (χ₁.comp (Cl.map le sub))).eventually z), td.eventually (near_tame val),
    td.eventually (lead_val hι (fun i => cl L U.S ((W i).mark L).τ) (fun i => cl L U.S ((W i).mark L).φ) oc)] with θ vd z val ld nz x st
  obtain ⟨a, a₀, z⟩ := z (nz L le _ sub) _ x ⟨fun _ => rfl, fun g => by simp [← cl_coe, Cl.map_cl _ _ g.2]⟩ st
  refine ⟨a, a₀, fun y arc => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Cl L.toSubgroup U.S →ₜ* Multiplicative ℤ_[p], ∀ g : L.toSubgroup, .ofAdd (y g) = ρ (toCl _ U.S g) := by
    have h := eT ▸ arc.hom
    obtain ⟨ρ, e⟩ := Mod.exists_cl_hom (L := L) (S := U.S) (y := fun g (_ : Unit) => y g)
      ⟨fun a x b z => funext fun _ => h.add a x b z, continuousOn_pi.2 fun _ => h.cont, fun w a g b c => funext fun _ => h.unr w a g b c⟩
    exact ⟨⟨.mk' (fun g => .ofAdd ((ρ g).toAdd ())) (by simp), IsFiniteZpModule.continuous (p := p) _⟩, fun g => congrFun (e g) ()⟩
  have tm : Tame ρ := fun w hw g m => (hρ g).symm.trans (arc.triv w hw g m g.2)
  have l₀ : Crys.Lead (fun ξ : Crys.Disc p C => (ξ (ρ g) : C)) 0 1 := by simpa using ((Crys.Lead.apply (C := C) (ρ g)).lower one_pos).add (.const 1)
  have := ((Crys.Lead.const a).mul l₀).mul (ld (fun i => (congrArg θ (kτ i)).trans (map_one θ)) (fun i => (congrArg θ (kφ i)).trans (map_one θ)) ρ (tm.units D))
  have vτ (i) : (ρ (cl L U.S ((W i).mark L).τ)).toAdd = y (mk (W i)).τ := by rw [cl_of_mem (deep i).isTau.1.2, ← hρ]; rfl
  have vφ (i) : (ρ (cl L U.S ((W i).mark L).φ)).toAdd = -(ArtinSoluble.G.deg D.K L (W i).w : ℤ_[p]) := by
    have e : (mk (W i)).φ ^ ArtinSoluble.G.deg D.K L (W i).w = ((W i).mark L).φ := conj_pow
    rw [cl_of_mem (deep i).isFrob.1, ← hρ, ← arc.frob _ ((reps P s le o).mem i) _ (e ▸ (deep i).isFrob.1), e]; rfl
  rw [eT]
  replace this := this.congr (F' := fun ξ => P.z L.toSubgroup U.S (⇑(χ₁ * θ.comp γ) ∘ cl D.K.toSubgroup T.S * tw y ξ) x) fun ξ _ => by
    rw [val ρ (tm.units D), ← mul_assoc]; exact (z y ρ tm hρ ξ).symm
  refine Tendsto.mono_right this (congrArg nhds ?_).ge
  · simp only [vτ, vφ, ArtinSoluble.G.ev, form, Expansion.mono, Finset.mul_sum, Pi.smul_apply, vd]
    exact Finset.sum_congr rfl fun J _ => by simp; ring

end ArtinSoluble.L.Purity₂.Tr
