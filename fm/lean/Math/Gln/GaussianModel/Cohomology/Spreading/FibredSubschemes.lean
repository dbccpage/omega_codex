import Gln.GaussianModel.Cohomology.Spreading.Koszul
import Gln.GaussianModel.Cohomology.Classes.Pullback
import Gln.GaussianModel.Cohomology.Classes.Pushforward
import Gln.GaussianModel.Cohomology.Classes.LineBundles.VectorBundleAction

noncomputable section

namespace GaussianCohomology.Spread

open Finset RamanujanBound Variety Function CategoryTheory

variable {k : Type} [Field k] {P W : Variety k} {σ : Type}

structure Fibred (p : Map P W) (σ : Type) where
  ν : P.G →+ ℤ
  τ : P.G
  t : σ → P.A
  mem (i : σ) : t i ∈ P.deg τ
  ν_τ : ν τ = 1
  injective : Injective p.deg
  exact : Exact p.deg ν
  onto : Surjective (MvPolynomial.eval₂Hom p.ring t)
  irr : P.irr = W.irr.map p.ring * Ideal.span (.range t)
  retract : ∃ r : P.A →+* W.A, ∀ a, r (p.ring a) = a

namespace Fibred

variable {p : Map P W} (F : Fibred p σ) {d : P.G} {b : P.A} {j : ℤ}

attribute [simp] ν_τ

@[simp] theorem ν_deg (g : W.G) : F.ν (p.deg g) = 0 := F.exact.apply_apply_eq_zero g

theorem split (d : P.G) : ∃ g, p.deg g + F.ν d • F.τ = d := ((F.exact (d - F.ν d • F.τ)).1 (by simp)).imp fun _ => eq_sub_iff_add_eq.1

theorem relProj : p.RelProj F.ν fun i => ⟨F.τ, F.t i, F.mem i⟩ :=
  ⟨F.injective, F.exact, fun n => ⟨n • F.τ, by simp⟩, fun _ => F.ν_τ, .of_surjective _ F.onto, congrArg _ F.irr⟩

theorem irr_le : P.irr ≤ (Ideal.span (.range F.t)).radical := F.irr.trans_le (Ideal.mul_le_inf.trans (inf_le_right.trans Ideal.le_radical))

theorem mem_pow (hb : b ∈ P.deg d) : letI := p.ring.toAlgebra; b ∈ ⨆ (n : ℕ) (_ : F.ν d = n), Submodule.span W.A (.range F.t) ^ n := by
  let _ := p.ring.toAlgebra
  rw [← P.O.proj_of_mem hb]
  clear hb
  obtain ⟨q, rfl⟩ := F.onto b
  induction q using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    refine W.O.induction (fun g a ha => ?_) (fun _ _ a b => by rw [map_add, map_add]; exact add_mem a b) a
    rw [P.O.proj_eq_ite (p.map_mem ha)]
    split_ifs with e
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp [← e]) (Submodule.algebraMap_mem (R := W.A) a))
    · exact zero_mem _
  | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
  | mul_X q i ih =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', ← smul_eq_mul, P.O.proj_smul_right (F.mem i)]
    refine iSup₂_le (a := Submodule.comap (LinearMap.mulRight W.A (F.t i)) (⨆ (n : ℕ) (_ : F.ν d = n), Submodule.span W.A (.range F.t) ^ n))
      (fun n e b hb => ?_) (@ih (d - F.τ))
    exact Submodule.mem_iSup_of_mem (n + 1) (Submodule.mem_iSup_of_mem (by simp at e; omega) (Submodule.mul_mem_mul hb (Submodule.subset_span ⟨i, rfl⟩)))

theorem eq_zero (hb : b ∈ P.deg d) (l : F.ν d < 0) : b = 0 := by
  simpa [show ∀ n : ℕ, F.ν d ≠ n by omega] using F.mem_pow hb

theorem exists_eq (hb : b ∈ P.deg d) (l : F.ν d = 0) : ∃ a, p.ring a = b := by
  let _ := p.ring.toAlgebra
  exact Submodule.mem_one.1 (iSup₂_le (a := (1 : Submodule W.A P.A)) (fun n e => by simp [show n = 0 by omega]) (F.mem_pow hb))

theorem mem_span (hb : b ∈ P.deg d) (l : 0 < F.ν d) : b ∈ Ideal.span (.range F.t) := by
  let _ := p.ring.toAlgebra
  refine iSup₂_le (a := (Ideal.span (.range F.t)).restrictScalars W.A) (fun n e => ?_) (F.mem_pow hb)
  obtain _ | n := n
  · omega
  exact Submodule.mul_le.2 fun a _ b hb => Ideal.mul_mem_left _ a (Submodule.span_le_restrictScalars W.A P.A _ hb)

include F in
theorem finite_push [Finite σ] [W.Projective] (d : P.G) : Module.Finite W.A (p.push (P.O.twist d)) := by
  let _ := p.ring.toAlgebra
  let U := Submodule.span W.A (.range F.t) ^ (F.ν d).toNat
  have : Module.Finite W.A U := .of_fg ((Submodule.fg_span (Set.toFinite _)).pow _)
  let u : p.push (P.O.twist d) →ₗ[W.A] P.A := ⟨(p.fromPush (P.O.twist d)).toAddHom, (p.fromPush _).map_smulₛₗ⟩
  refine .of_injective (u.codRestrict U ?_) fun x y e => p.fromPush_injective _ F.injective congr(($e).1)
  refine Mod.induction _ (fun g x hx => ?_) fun _ _ => (U.comap u).add_mem
  exact iSup₂_le (a := U) (fun n e => by simp at e; simp [U, e]) (F.mem_pow (p.fromPush_mem hx))

variable [p.Linear] {R : Type} [Ring R] [Algebra k R] {L Z : P.Rep R}

def row (Z : P.Rep R) (j : ℤ) : W.Rep R := (Z.twist (j • F.τ)).push p

def rowMap (f : L ⟶ Z) (j : ℤ) : F.row L j ⟶ F.row Z j := Rep.pushMap (Rep.twistMap f _) p

def out : F.row Z j →ₛₗ[p.ring] Z := p.fromPush (Z.toMod.twist (j • F.τ))

theorem out_injective : Injective (F.out : F.row Z j → Z) := p.fromPush_injective _ F.injective

@[simp] theorem out_rowMap (f : L ⟶ Z) (y : F.row L j) : F.out (F.rowMap f j y) = f (F.out y) := p.fromPush_pushMap (Mod.twistMap f.mod _) y

@[simp] theorem out_act (r : R) (y : F.row Z j) : F.out ((F.row Z j).act r y) = Z.act r (F.out y) := (Z.twist _).fromPush_act p r y

theorem out_mem {g : W.G} {y : F.row Z j} (h : y ∈ (F.row Z j).deg g) : F.out y ∈ Z.deg (p.deg g + j • F.τ) := p.fromPush_mem h

theorem exists_out (e : F.ν d = j) {z : Z} (h : z ∈ Z.deg d) : ∃ y : F.row Z j, F.out y = z :=
  have ⟨g, q⟩ := F.split d
  ⟨p.toPush (Z.toMod.twist (j • F.τ)) g ⟨z, Z.mem_of_eq h (e ▸ q.symm)⟩, p.fromPush_toPush ..⟩

theorem out_mem_of {U : Submodule P.A Z} (h : ∀ d, F.ν d = j → ∀ z ∈ Z.deg d, z ∈ U) (y : F.row Z j) : F.out y ∈ U :=
  Mod.induction _ (fun _ _ hy => h _ (by simp) _ (F.out_mem hy)) (fun _ _ => (U.comap F.out).add_mem) y

theorem mem_range_rowMap {f : L ⟶ Z} {y : F.row Z j} (h : F.out y ∈ f.hom.range) : y ∈ (F.rowMap f j).hom.range :=
  (p.pushMap_exact (u := Mod.twistMap f.mod (j • F.τ)) (v := Mod.twistMap (Rep.toCoker f).mod _) f.hom.exact_map_mkQ_range y).1 <|
    F.out_injective (Z := Rep.coker f) ((F.out_rowMap (Rep.toCoker f) y).trans (((Submodule.Quotient.mk_eq_zero _).2 h).trans (map_zero _).symm))

theorem bijective_rowMap {f : L ⟶ Z} (i : Injective f.hom) (h : ∀ d, F.ν d = j → ∀ z ∈ Z.deg d, z ∈ f.hom.range) : Bijective (F.rowMap f j).hom :=
  ⟨p.pushMap_injective (u := Mod.twistMap f.mod _) i, fun y => F.mem_range_rowMap (F.out_mem_of h y)⟩

def Low (Z : P.Rep R) (j : ℤ) : Prop := ∀ d, F.ν d < j → ∀ z ∈ Z.deg d, z = 0

def Onto (f : L ⟶ Z) (j : ℤ) : Prop := ∀ a ∈ W.irr, ∀ d, F.ν d < j → ∀ z ∈ Z.deg d, z ∈ sat (p.ring a) f.hom.range

variable {F} in
theorem Onto.short {f : L ⟶ Z} {J : ℤ} (h : F.Onto f J) (l : j < J) : (F.row (Rep.ker f) j).Short (F.row L j) (F.row Z j) := by
  have e : Exact (F.rowMap (Rep.fromKer f) j).hom (F.rowMap f j).hom :=
    p.pushMap_exact (u := Mod.twistMap (Rep.fromKer f).mod (j • F.τ)) (v := Mod.twistMap f.mod _) f.hom.exact_subtype_ker_map
  have i : Injective (F.rowMap (Rep.fromKer f) j).hom := p.pushMap_injective (u := Mod.twistMap (Rep.fromKer f).mod _) Subtype.val_injective
  refine .of_shortExact (F.rowMap (Rep.fromKer f) j) (F.rowMap f j) ⟨fun y z => (injective_iff_map_eq_zero _).1 i y z ▸ zero_mem _,
    fun y => e.apply_apply_eq_zero y ▸ zero_mem _, fun y z a _ => ⟨0, by simpa using (e y).1 z⟩, fun y a ha => ?_⟩
  exact Exists.imp (fun n q => F.mem_range_rowMap (by rwa [map_smulₛₗ, map_pow])) (F.out_mem_of (fun d e => h a ha d (e ▸ l)) y)

abbrev ind (T : W.Rep R) (j : ℤ) : P.Rep R := (T.pull p).twist (-(j • F.τ))

variable (T : W.Rep R)

theorem low_ind (j : ℤ) : F.Low (F.ind T j) j := fun d l z hz =>
  p.pull_induction (M := T.toMod) hz (fun g h b hb y _ e => by rw [F.eq_zero hb (by have := congr(F.ν $e); simp at this; omega), zero_smul])
    fun _ _ a b => by rw [a, b, add_zero]

theorem exists_unit (j : ℤ) : ∃ e : T ⟶ F.row (F.ind T j) j, Bijective e.hom ∧ ∀ y, F.out (e y) = p.toPull T y := by
  obtain ⟨e, he⟩ : ∃ e : T.toMod ⟶ (F.row (F.ind T j) j).toMod, ∀ y, F.out (e y) = p.toPull T y :=
    p.exists_pushLift ((F.ind T j).toMod.twist (j • F.τ)) T.toMod (p.toPull T) fun g y h => (p.pull T.toMod).mem_of_eq (p.toPull_mem h) (by simp)
  refine ⟨⟨e, fun r y => F.out_injective (by rw [out_act, he, he]; rfl)⟩, ⟨fun x y q => ?_, fun y => ?_⟩, he⟩
  · obtain ⟨r, hr⟩ := F.retract
    let _ := Module.compHom T r
    have := congr(p.descLin (T := T) ⟨.id T, fun a y => congrArg (· • y) (hr a).symm⟩ $((he x).symm.trans ((congrArg F.out q).trans (he y))))
    rwa [p.descLin_toPull, p.descLin_toPull] at this
  · refine Mod.induction _ (fun g y hy => ?_) (fun _ _ => e.hom.range.add_mem) y
    obtain ⟨x, q⟩ : ∃ x, p.toPull T x = F.out y := by
      refine p.pull_induction (M := T.toMod) (C := fun z => ∃ x, p.toPull T x = z) (F.out_mem hy) (fun g h b hb x _ e => ?_)
        fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [map_add, a, b]⟩
      obtain ⟨a, rfl⟩ := F.exists_eq hb (by simpa using congr(F.ν $e))
      exact ⟨a • x, map_smulₛₗ ..⟩
    exact ⟨x, F.out_injective ((he x).trans q)⟩

variable {T}

theorem exists_desc (u : T ⟶ F.row Z j) : ∃ f : F.ind T j ⟶ Z, ∀ y, f (p.toPull T y) = F.out (u y) := by
  let f := p.pullDesc T.toMod (Z.toMod.twist (j • F.τ)) (F.out.comp u.hom) fun g y h => F.out_mem (u.mod.map_mem h)
  have e (y) : f (p.toPull T y) = F.out (u y) := p.descLin_toPull ..
  refine ⟨⟨⟨f.hom, fun h => Z.mem_of_eq (f.map_mem h) (by simp)⟩, fun r => ?_⟩, e⟩
  exact LinearMap.congr_fun (Map.Pull.ext p (u := f.hom ∘ₗ (T.pull p).act r) (v := Z.act r ∘ₗ f.hom) fun y =>
    (e (T.act r y)).trans (by rw [u.comm, out_act, ← e]; rfl))

variable [W.Projective] [Norm R] [Neumann R]

theorem isSheaf_tensor (s : T.IsSheaf) (flat : W.FlatOn .univ T) (V : W.Mod) [Module.Finite W.A V] : (T.tensor V).IsSheaf := by
  choose n d u onto using fun V : {V : W.Mod // Module.Finite W.A V} => @Mod.exists_finite_free _ _ _ V.1 V.2
  let K (i : ℕ) : {V : W.Mod // Module.Finite W.A V} := i.rec ⟨V, ‹_›⟩ fun _ V => ⟨Mod.ker (u V), inferInstance⟩
  refine Rep.isSheaf_of_resolution (K := fun i => T.tensor (K i).1) (L := fun i => T.tensor (W.free (d (K i)))) (fun i => ?_)
    (fun i => s.tensor ⟨inferInstance, flatOn_of_flat⟩) 0
  exact .of_shortExact (Rep.tensorMap (𝟙 T) (Mod.incl _ (u (K i)).hom.ker)) (Rep.tensorMap (𝟙 T) (u (K i))) <|
    .of_on (f := Mod.tensorMap (𝟙 T.toMod) (Mod.incl _ (u (K i)).hom.ker)) (g := Mod.tensorMap (𝟙 T.toMod) (u (K i)))
      (flat.injOn_lTensor (.of_injective (u (K i)).hom.ker.injective_subtype))
      (flat.exactOn_lTensor (.of_exact (u (K i)).hom.exact_subtype_ker_map)) (.of_surjective (LinearMap.lTensor_surjective _ (onto _)))

theorem isSheaf_row_ind [Finite σ] (s : T.IsSheaf) (flat : W.FlatOn .univ T) (j l : ℤ) : (F.row (F.ind T j) l).IsSheaf := by
  let N := P.O.twist (l • F.τ - j • F.τ)
  have := F.finite_push (l • F.τ - j • F.τ)
  let a : T.tensor (p.push N) ⟶ ((T.pull p).tensor N).push p := ⟨p.projection N T.toMod, fun r x => x.inductionOn (fun x y =>
    p.fromPush_injective _ F.injective ((p.fromPush_projection N T.toMod (T.act r x) y).trans
      ((((T.pull p).tensor N).fromPush_act p r _).trans (congrArg _ (p.fromPush_projection N T.toMod x y))).symm))
    fun _ _ a b => by simp only [map_add, a, b]⟩
  let b : (T.pull p).tensor N ⟶ (F.ind T j).twist (l • F.τ) := ⟨⟨(TensorProduct.rid P.A (p.Pull T)).toLinearMap, fun h =>
    Mod.tensor_induction (M := p.pull T.toMod) (N := N) h (fun _ _ x hx y hy e => (p.pull T.toMod).smul_mem' hy hx (by rw [← e]; abel))
      fun _ _ a b => by rw [map_add]; exact add_mem a b⟩,
    fun r x => x.inductionOn (fun x y => (((T.pull p).act r).map_smul y x).symm) fun _ _ a b => by simp only [map_add, a, b]⟩
  have e := (TensorProduct.rid P.A (p.Pull T)).bijective
  exact ((Rep.like_of_bijective a (p.projection_bijective ..)).trans (Rep.like_of_bijective (Rep.pushMap b p)
    ⟨p.pushMap_injective (u := b.mod) e.1, p.pushMap_surjective (u := b.mod) e.2⟩)).isSheaf (isSheaf_tensor s flat _)

end Fibred

end GaussianCohomology.Spread
