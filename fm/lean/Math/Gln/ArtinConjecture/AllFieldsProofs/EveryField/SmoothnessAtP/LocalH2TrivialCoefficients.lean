import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.PoitouTateDuality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP.LocH2Aux
open ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Function IsLocalRing Filter
open LocalPair (LG incl toLoc Killed)

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p}

theorem isUnit_one_add_p : IsUnit ((1 : ℤ_[p]) + p) := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  by_contra h
  have h1 : (1 : ℤ_[p]) + p ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal _).2 h
  have : (1 : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by simpa using sub_mem h1 hp
  exact (maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem exists_g (hw : w ∈ pPlaces p) :
    ∃ (g : K.toSubgroup) (n : ℕ), n ≠ 0 ∧ (g : 𝔾 p) ∈ w.D ∧ (eps p g : ℤ_[p]) = (1 + p) ^ n := by
  obtain ⟨g, hgI, hg⟩ := exists_mem_I_eps_eq hw isUnit_one_add_p.unit
  obtain ⟨n, hn, -, hK⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K.toSubgroup)) g
  refine ⟨⟨g ^ n, hK⟩, n, hn.ne', w.D.pow_mem (w.I_le_D hgI) n, ?_⟩
  simp [map_pow, hg]

variable {B Y : Type} [CommRing B] [AddCommGroup Y] [Module B Y]

theorem mem_Z2 (kY : Killed B Y) (e : LG K w → LG K w → Y) (ce : IsCont B fun x : LG K w × LG K w => e x.1 x.2)
    (rel : ∀ a b d, e (a * b) d + e a b = e b d + e a (b * d)) :
    (fun a b => e (toLoc w a) (toLoc w b)) ∈ Z2 (Representation.trivial ℤ K.toSubgroup Y) w.D := by
  obtain ⟨U, hU⟩ := Selmer.uniform_right (kY.const ce)
  obtain ⟨V, hV⟩ := Selmer.uniform_right ((kY.const ce).comp_continuous continuous_swap)
  refine ⟨⟨U ⊓ V, fun a b u v ha hb hu hv h1 h2 => ?_⟩, fun a b u ha hb hu => ?_⟩ <;>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, u, rfl⟩ := And.intro (LocalPair.exists_incl ha)
      (And.intro (LocalPair.exists_incl hb) (LocalPair.exists_incl hu))
  · obtain ⟨v, rfl⟩ := LocalPair.exists_incl hv
    simp only [← map_mul, LocalPair.toLoc_incl]
    exact (hU u h1.1 a _).trans (hV v h2.2 b a)
  · simp only [← map_mul, LocalPair.toLoc_incl, Representation.trivial_apply]
    exact rel a b u


theorem smoothOn_incl {U : K.toSubgroup → Y} (hU : SmoothOn w.D U) : IsLocallyConstant fun g : LG K w => U (incl w g) := by
  obtain ⟨V, hV⟩ := hU
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : LG K w => ((x⁻¹ * y : LG K w) : 𝔾 p) :=
    continuous_subtype_val.comp (continuous_const.mul continuous_id)
  have h1 : ∀ᶠ y in nhds x, ((x⁻¹ * y : LG K w) : 𝔾 p) ∈ (V : Set (𝔾 p)) :=
    by
      have hV1 : (V : Set (𝔾 p)) ∈ nhds (1 : 𝔾 p) := V.toOpenSubgroup.isOpen.mem_nhds V.toOpenSubgroup.one_mem
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hV1)
  filter_upwards [h1] with y hy
  have := hV (incl w x) (incl w (x⁻¹ * y)) x.2.1 (x⁻¹ * y).2.1 hy
  rwa [← map_mul, mul_inv_cancel_left] at this

theorem fin_step [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] (hp : (p : B) ∈ maximalIdeal B)
    {g0 : K.toSubgroup} {n : ℕ} (hg0 : (g0 : 𝔾 p) ∈ w.D) (he0 : (eps p g0 : ℤ_[p]) = (1 + p) ^ n) (kY : Killed B Y)
    (e : LG K w → LG K w → Y) (ce : IsCont B fun x : LG K w × LG K w => e x.1 x.2)
    (rel : ∀ a b d, e (a * b) d + e a b = e b d + e a (b * d)) :
    ∃ U : LG K w → Y, IsCont B U ∧ ∀ a b, (((1 + p : B)) ^ n - 1) • e a b = U b - U (a * b) + U a := by
  classical
  have hpn : (p : B) ∈ nonunits B := (mem_maximalIdeal _).1 hp
  have pt : IsTorsionKilledByPow p Y := kY.tors hpn
  obtain ⟨ψ⟩ := padicHom_nonempty hp
  have hρ (g : K.toSubgroup) (m : Y) : Representation.trivial ℤ K.toSubgroup Y g m = m := Representation.trivial_apply ℤ g m
  have sρ : Smooth (Representation.trivial ℤ K.toSubgroup Y) := fun m =>
    ⟨{ toOpenSubgroup := ⊤, isNormal' := by simpa using (inferInstance : (⊤ : Subgroup (𝔾 p)).Normal) }, fun g _ => hρ g m⟩
  have z := mem_Z2 kY e ce rel
  have z' := mem_Z2 kY (fun a b => ((1 + p : B) ^ n - 1) • e a b) (ce.const_smul _) fun a b d => by simp only [← smul_add, rel]
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _
    (trace (Representation.trivial ℤ K.toSubgroup Y) w fun a b => e (toLoc w a) (toLoc w b))
  have hk : ((1 + p : B) ^ n - 1) • m ∈ coinvRel (Representation.trivial ℤ K.toSubgroup Y) w := by
    have h : Representation.trivial ℤ K.toSubgroup Y g0 m - pmul (eps p g0 : ℤ_[p]) m ∈
        coinvRel (Representation.trivial ℤ K.toSubgroup Y) w := Submodule.subset_span ⟨g0, m, hg0, rfl⟩
    have e1 : Representation.trivial ℤ K.toSubgroup Y g0 m - pmul (eps p g0 : ℤ_[p]) m = -(((1 + p : B) ^ n - 1) • m) := by
      rw [hρ, kY.pmul hpn ψ, he0, map_pow, map_add, map_one, map_natCast, sub_smul, one_smul]; abel
    rw [e1] at h
    exact neg_neg (((1 + p : B) ^ n - 1) • m) ▸ neg_mem h
  have t := trace_map (ρ' := Representation.trivial ℤ K.toSubgroup Y) pt pt (DistribSMul.toAddMonoidHom Y ((1 + p : B) ^ n - 1))
    (fun g _ m => by simp only [hρ]) z hm.symm
  obtain ⟨U, sU, hU⟩ := (trace_eq_zero_iff sρ pt z').1 (t.trans ((Submodule.Quotient.mk_eq_zero _).2 hk))
  refine ⟨fun g => U (incl w g), .of_isLocallyConstant (smoothOn_incl sU), fun a b => ?_⟩
  have := hU (incl w a) (incl w b) a.2.1 b.2.1
  simpa only [LocalPair.toLoc_incl, hρ, map_mul] using this

abbrev trivialCharacterRep₂ (K : LimitField p) (B : Type) [CommRing B] : MatRep K.toSubgroup (Fin 1) B := 1

theorem isRep_trivialCharacterRep [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (S : Set (Place p)) : (trivialCharacterRep₂ K B).IsRep B S :=
  ⟨(mem_maximalIdeal _).1 hp, fun _ _ => IsCont.const _, fun _ _ => rfl⟩

theorem exists_hom_pres [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] (hp : (p : B) ∈ maximalIdeal B)
    (w : Place p) : ∃ (N : ℕ) (u : LG K w → Matrix (Fin 1) (Fin N) B), ∀ (Y : Type) [AddCommGroup Y] [Module B Y]
      (d : LG K w → Y), IsCont B d → (∀ a b, d (a * b) = d a + d b) → ∃ x : Fin N → Y, ∀ t, d t = mvec (u t) x 0 := by
  obtain ⟨m, N, D, u, -, P, -⟩ := (isRep_trivialCharacterRep (K := K) hp ∅).exists_presents_local w
  refine ⟨N, u, fun Y _ _ d hd hm => ?_⟩
  have h : (fun t (_ : Fin 1) => d t) ∈ MatRep.cocycleFam B ((trivialCharacterRep₂ K B).res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)) ∅ Y := by
    refine ⟨fun a b => funext fun i => ?_, ?_, fun _ h => h.elim⟩
    · simp only [MatRep.tensor, MatRep.res, MatRep.pull, MonoidHom.coe_mk, OneHom.coe_mk, matVecLin_apply, Pi.add_apply, hm]
      simp only [MonoidHom.comp_apply, trivialCharacterRep₂, MonoidHom.one_apply, matVec_one]
    · exact hd.map (LinearMap.pi fun _ : Fin 1 => LinearMap.id)
  obtain ⟨x, -, hx⟩ := (P Y).surjOn h
  exact ⟨x, fun t => (congrFun (congrFun hx t) 0).symm⟩

theorem lim_step [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) {g0 : K.toSubgroup} {n : ℕ} (hg0 : (g0 : 𝔾 p) ∈ w.D)
    (he0 : (eps p g0 : ℤ_[p]) = (1 + p) ^ n) {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (c : LG K w → LG K w → M) (cc : IsCont B fun x : LG K w × LG K w => c x.1 x.2)
    (rel : ∀ a b d, c (a * b) d + c a b = c b d + c a (b * d)) :
    ∃ u : LG K w → M, IsCont B u ∧ ∀ a b, ((1 + p : B) ^ n - 1) • c a b = u b - u (a * b) + u a := by
  classical
  obtain ⟨N, u, hu⟩ := exists_hom_pres (K := K) hp w
  let q (j : ℕ) : M →ₗ[B] M ⧸ Model.fil B M j := (Model.fil B M j).mkQ
  let P (j : ℕ) (x : LG K w → M) : Prop := IsCont B (fun g => q j (x g)) ∧
    ∀ a b, q j (((1 + p : B) ^ n - 1) • c a b) = q j (x b) - q j (x (a * b)) + q j (x a)
  let s (j : ℕ) : AffineSubspace B (LG K w → M) :=
    { carrier := {x | P j x}
      smul_vsub_vadd_mem' := fun r x y z hx hy hz => by
        refine ⟨?_, fun a b => ?_⟩
        · have := ((hx.1.sub hy.1).const_smul r).add hz.1
          simpa only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub] using this
        · simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub]
          have hx2 := hx.2 a b
          have hy2 := hy.2 a b
          have hz2 := hz.2 a b
          simp only [map_smul] at hx2 hy2 hz2
          linear_combination (norm := module) r • hx2 - r • hy2 + hz2 }
  have hs (j : ℕ) (x : LG K w → M) : x ∈ s j ↔ P j x := Iff.rfl
  obtain ⟨z, hz⟩ := ArtinAllFields.EF.Sha.mittag (A := B) (M := LG K w → M) (F := fun j => LG K w → M ⧸ Model.fil B M j)
    (fun j => (q j).compLeft (LG K w)) s
    (fun i j l x hx => by
      rw [hs] at hx ⊢
      let f := Submodule.factor (Model.fil_anti (A := B) (X := M) l)
      refine ⟨?_, fun a b => ?_⟩
      · simpa only [q, f, Submodule.factor_mk] using hx.1.map f
      · have := congrArg f (hx.2 a b)
        simpa only [map_add, map_sub, q, f, Submodule.factor_mk] using this)
    (fun j => by
      obtain ⟨U, hU, hUe⟩ := fin_step hp hg0 he0 (LocalPair.killed_quot (A := B) (X := M) j) (fun a b => q j (c a b))
        (cc.map (q j)) (fun a b d => by simp only [← map_add, rel])
      choose x hx using fun g => Submodule.mkQ_surjective (Model.fil B M j) (U g)
      refine ⟨x, (hs j x).2 ⟨?_, fun a b => ?_⟩⟩
      · have : (fun g => q j (x g)) = U := funext hx
        rw [this]; exact hU
      · simp only [q, hx, map_smul]; exact hUe a b)
    (fun j => by
      have := ArtinAllFields.EF.Sha.isArtinian_quot B M j
      let L : (Fin N → M ⧸ Model.fil B M j) →ₗ[B] (LG K w → M ⧸ Model.fil B M j) :=
        LinearMap.pi fun t => (LinearMap.proj 0).comp (matVecLin (M ⧸ Model.fil B M j) (u t))
      refine ⟨LinearMap.range L, isArtinian_of_surjective _ L.rangeRestrict L.surjective_rangeRestrict, fun x hx y hy => ?_⟩
      rw [hs] at hx hy
      obtain ⟨v, hv⟩ := hu (M ⧸ Model.fil B M j) (fun g => q j (x g) - q j (y g)) (hx.1.sub hy.1)
        (fun a b => by linear_combination (norm := module) hx.2 a b - hy.2 a b)
      refine ⟨v, funext fun t => ?_⟩
      simp only [L, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, matVecLin_apply, LinearMap.compLeft_apply,
        Function.comp_apply, Pi.sub_apply, map_sub]
      exact (hv t).symm)
  have lim (t : LG K w) : ∃ y : M, ∀ j, q j (z j t) = q j y := by
    obtain ⟨y, e⟩ := Model.fil_complete (A := B) (fun j => z j t) fun i j l => by
      induction j, l using Nat.le_induction with
      | base => simp
      | succ j l ih =>
          have h1 : z j t - z (j + 1) t ∈ Model.fil B M j :=
            (Submodule.Quotient.eq _).1 (congrFun (hz j).2 t).symm
          simpa using add_mem ih (Model.fil_anti l h1)
    exact ⟨y, fun j => (Submodule.Quotient.eq _).2 (e j)⟩
  choose y hy using lim
  refine ⟨y, isCont_iff_of_finite.2 fun j t => ?_, fun a b => ?_⟩
  · have lc := (LocalPair.killed_quot (A := B) (X := M) j).const ((hs j _).1 (hz j).1).1
    simp only [hy] at lc
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 lc t] with t' ht'
    exact (Submodule.Quotient.eq _).1 ht'
  · refine sub_eq_zero.1 (Model.fil_sep (A := B) fun j => ?_)
    have h := ((hs j _).1 (hz j).1).2 a b
    rw [hy, hy, hy] at h
    have h2 : q j (((1 + p : B) ^ n - 1) • c a b) = q j (y b - y (a * b) + y a) := by rw [map_add, map_sub]; exact h
    exact (Submodule.Quotient.eq _).1 h2

theorem main {w : Place p} (hw : w ∈ pPlaces p) (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B]
    [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ] (hpB : (p : B) ∈ maximalIdeal B)
    (c : LG K w → LG K w → κ) (cc : IsCont B fun g : LG K w × LG K w => c g.1 g.2)
    (rel : ∀ a b d, c (a * b) d + c a b = c b d + c a (b * d)) :
    ∃ u : LG K w → κ, IsCont B u ∧ ∀ a b, c a b = u b - u (a * b) + u a := by
  classical
  obtain ⟨g0, n, hn, hg0, he0⟩ := exists_g (K := K) hw
  let N := Submodule.span B (Set.range fun x : LG K w × LG K w => c x.1 x.2)
  have : Module.Finite B N := Module.Finite.iff_fg.2 cc.fg_span
  let c' : LG K w → LG K w → N := fun a b => ⟨c a b, Submodule.subset_span ⟨(a, b), rfl⟩⟩
  have cc' : IsCont B fun x : LG K w × LG K w => c' x.1 x.2 := .of_injective N.subtype Subtype.val_injective cc
  obtain ⟨u, hu, e⟩ := lim_step hpB hg0 he0 c' cc' fun a b d => Subtype.ext (by simpa [c'] using rel a b d)
  set k : κ := (1 + p : κ) ^ n - 1 with hk
  have k0 : k ≠ 0 := by
    rw [hk, sub_ne_zero]
    have : ((1 + p) ^ n : ℕ) ≠ 1 := (Nat.one_lt_pow hn (by have := (Fact.out : p.Prime).one_lt; omega)).ne'
    exact_mod_cast this
  have ek : algebraMap B κ ((1 + p : B) ^ n - 1) = k := by simp [hk]
  refine ⟨fun g => k⁻¹ * (u g : κ), hu.map ((LinearMap.mulLeft B k⁻¹).comp N.subtype), fun a b => ?_⟩
  have h := congrArg Subtype.val (e a b)
  simp only [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub, Algebra.smul_def, ek, c'] at h
  rw [← mul_sub, ← mul_add, ← h, ← mul_assoc, inv_mul_cancel₀ k0, one_mul]

end ArtinAllFieldsProofs.LiftingAtP.LocH2Aux
