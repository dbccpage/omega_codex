import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
namespace ConormalRestriction
variable {h : S.HasStep S' ψ} {V : StepUnits h} {Λ R : Type} [CommRing Λ] [CommRing R]

open TrivSqZeroExt in
def jet (z : Λ →+* R) (d : Derivation ℤ Λ Λ) : Λ →+* TrivSqZeroExt R R where
  toFun x := inl (z x) + inr (z (d x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_comm]

open TrivSqZeroExt in
theorem exists_jets (p : ℕ) (l : Λ →+* R) (d : Derivation ℤ Λ Λ) (d' : Derivation ℤ R R) :
    ∃ (Q : Type) (_ : CommRing Q) (I : Ideal Q) (_ : IsAdicComplete I Q) (J J' : Λ →+* Q), (p : Q) ∈ I ∧ (∀ x, J x - J' x ∈ I) ∧
      ∀ x, J x = J' x ↔ (p : R) ∣ l (d x) - d' (l x) := by
  obtain ⟨Q, _, q, hq⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : R →+* Q), ∀ x, q x = 0 ↔ (p : R) ∣ x := ⟨_, _, _, Ideal.Quotient.eq_zero_iff_dvd _⟩
  exact ⟨_, _, kerIdeal Q Q, complete_of_nilpotent ⟨2, kerIdeal_sq Q Q⟩, jet (q.comp l) d, (jet q d').comp l,
    by simpa [kerIdeal] using (hq p).2 dvd_rfl, by simp [kerIdeal, jet], by simp [← hq, jet, sub_eq_zero, TrivSqZeroExt.ext_iff]⟩

def mkDer (d : R →+ R) (h : ∀ x y, d (x * y) = x * d y + y * d x) : Derivation ℤ R R := .mk' d.toIntLinearMap h

variable (V Λ) in
structure Twists : Type 1 where
  R : Type
  [ring : CommRing R]
  [cnl : IsCNL R]
  w : Pt Λ S'.LevelClassGroup R
  inc : Λ →+* R
  ret : R →+* Λ
  der : S'.U₀ → Derivation ℤ R R
  g : R ≃+* R
  isFFinite : FFinite p R
  smooth : IsCoord ![(p : R)]
  inc_eq : ∀ x, w (algebraMap Λ _ x) = inc x
  ret_eq : ∀ μ, ret (w μ) = aug Λ _ μ
  tors : ∀ c, IsOfFinOrder c → w (of Λ c) = 1
  der_inc : ∀ a x, der a (inc x) = 0
  der_of : ∀ (a : S'.U₀) x, (p : R) ∣ der a (w (of Λ (S'.toCl x))) - (S'.kummerClass a x).val * w (of Λ (S'.toCl x))
  g_eq : ∀ μ, g (w μ) = w (push Λ V.conj.onCl μ)
  onto : Function.Surjective w
attribute [instance] Twists.ring Twists.cnl

variable (V) in
theorem nonempty_twists [IsCNL Λ] [FFinite p Λ] (sm : IsCoord ![(p : Λ)]) : Nonempty (Twists V Λ) := by
  obtain ⟨reg, pm, ind⟩ := sm
  have := PComplete.of_mem (p := p) _ (pm 0)
  obtain ⟨Γ, _, _, _, _, π, su, ker⟩ : ∃ (Γ : Type) (_ : CommGroup Γ) (_ : TopologicalSpace Γ) (_ : IsFiniteZpModule p Γ) (_ : IsMulTorsionFree Γ)
      (π : S'.LevelClassGroup →ₜ* Γ), Function.Surjective π ∧ ∀ c, π c = 1 ↔ IsOfFinOrder c :=
    ⟨S'.LevelClassGroup ⧸ CommGroup.torsion _, inferInstance, inferInstance, inferInstance, inferInstance, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
      QuotientGroup.mk_surjective, QuotientGroup.eq_one_iff⟩
  have onto := push_surjective (A := Λ) su
  have act (c : S'.LevelClassGroup →ₜ* S'.LevelClassGroup) : ∃ g : Iwasawa Λ Γ →+* Iwasawa Λ Γ, ∀ μ, g (push Λ π μ) = push Λ π (push Λ c μ) :=
    ⟨_, (push Λ π).toRingHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto) ⟨((push Λ π).comp (push Λ c)).toRingHom,
      (ker_push π).le.trans (augIdeal_le.2 fun x hx => by
        have : π (c x) = 1 := (ker _).2 (c.toMonoidHom.isOfFinOrder ((ker _).1 hx))
        simp [this])⟩⟩
  obtain ⟨g, hg⟩ := act V.conj.onCl
  obtain ⟨g', hg'⟩ := act V.conj.inv.onCl
  have inv {c c' : S'.LevelClassGroup →ₜ* S'.LevelClassGroup} (e : ∀ x, c (c' x) = x) (μ : Iwasawa Λ S'.LevelClassGroup) : push Λ c (push Λ c' μ) = μ := by
    have := Pt.pull_pull (.univ Λ S'.LevelClassGroup) c c'
    rw [show c.comp c' = .id _ from ContinuousMonoidHom.ext e, Pt.pull_id] at this
    exact RingHom.congr_fun this μ
  have ex (a : S'.U₀) : ∃ d : Iwasawa Λ Γ →+ Iwasawa Λ Γ, (∀ x y, d (x * y) = x * d y + y * d x) ∧ (∀ x, d (algebraMap Λ _ x) = 0) ∧
      ∀ x, (p : Iwasawa Λ Γ) ∣ d (of Λ (π (S'.toCl x))) - (S'.kummerClass a x).val * of Λ (π (S'.toCl x)) := by
    obtain ⟨η, hη, e⟩ := SelmerMatrixPencil.exists_lift (BaseChange₃.hypU_of_full h.large'.toFull) a
    have su' : Function.Surjective fun x => π (S'.toCl x) := su.comp (toCl_surjective _ _)
    obtain ⟨c, hc⟩ : ∃ c : Γ → ℤ_[p], ∀ x, c (π (S'.toCl x)) = η x := ⟨_, Function.FactorsThrough.extend_apply (f := fun x => π (S'.toCl x)) (fun x y e => by
      rw [← mul_inv_cancel_left x y, hη.1, SelmerMatrixPencil.torsion_padic hη (g := x⁻¹ * y) ((ker _).1 (by simpa [inv_mul_eq_one] using e)), add_zero]) 0⟩
    have add : ∀ x y, c (x * y) = c x + c y := su'.forall₂.2 fun x y => by simp only [← map_mul, hc, hη.1]
    obtain ⟨Δ, mul, const, val⟩ := SelmerMatrixPencil.exists_diff (dvd_zero p) (fun x => padicIntHom p (Iwasawa Λ Γ) (c x))
      (by simp [show c 1 = 0 by simpa using add 1 1]) (by simp [add])
    refine ⟨Δ, fun x y => by simpa using mul x y, const, fun x => SelmerMatrixPencil.dvd_iff.2 fun R _ z hp => ?_⟩
    change z (Δ _) = _
    rw [val, hc, map_mul, map_mul, map_natCast, ← e]
    exact congrArg (· * _) (SelmerMatrixPencil.map_padicInt_eq_toZMod_val hp (z.comp _) _)
  choose d mul const val using ex
  have mx {x} : aug Λ Γ x ∈ maximalIdeal Λ ↔ x ∈ maximalIdeal _ := not_congr (isUnit_iff x).symm
  refine ⟨Iwasawa Λ Γ, (push Λ π).toRingHom, algebraMap Λ _, (aug Λ Γ).toRingHom, fun a => mkDer (d a) (mul a),
    .ofRingHom g g' (RingHom.ext (onto.forall.2 fun μ => ?_)) (RingHom.ext (onto.forall.2 fun μ => ?_)), inferInstance,
    ⟨inferInstance, fun i => mx.1 (by simpa using pm 0), fun c hc i => mx.1 (ind (fun i => aug Λ Γ (c i)) ?_ i)⟩, (push Λ π).commutes,
    aug_push π, fun c hc => by simp [(ker c).2 hc], const, fun a x => by have := val a x; rwa [← push_of] at this, hg, onto⟩
  · simp [hg, hg', inv V.conj.onCl_inv]
  · rw [RingHom.comp_apply, hg, hg', inv (by simpa only [inv_inv] using V.conj.inv.onCl_inv)]; rfl
  · simpa using Ideal.le_comap_pow (aug Λ Γ) 2 (Ideal.pow_right_mono (J := (maximalIdeal Λ).comap (aug Λ Γ)) (fun _ => mx.2) 2 hc)

namespace Twists
variable (W : Twists V Λ)

theorem ret_inc (x) : W.ret (W.inc x) = x := by simp [← inc_eq, ret_eq]
theorem g_inc (x) : W.g (W.inc x) = W.inc x := by simp [← inc_eq, g_eq]
theorem ret_onto : Function.Surjective W.ret := fun x => ⟨_, W.ret_inc x⟩
instance : IsLocalHom W.inc := ⟨fun x u => W.ret_inc x ▸ u.map W.ret⟩

theorem g_der [IsNoetherianRing Λ] [FFinite p Λ] [PComplete p Λ] (a) : ∀ x, (p : W.R) ∣ W.g (W.der a x) - W.der (V.act a) (W.g x) := by
  obtain ⟨Q, _, I, _, J, J', hp, sub, iff⟩ := exists_jets p (W.g : W.R →+* W.R) (W.der a) (W.der (V.act a))
  refine W.onto.forall.2 fun μ => (iff _).1 (RingHom.congr_fun ((PEtale.iwasawa p Λ S'.LevelClassGroup).ext (x := J.comp W.w) (y := J'.comp W.w) I (Ideal.le_radical hp)
    (MonoidAlgebra.ringHom_ext (fun x => (iff _).2 ?_) fun c => (iff _).2 ?_) fun _ => sub _) μ)
  · simp [Algebra.smul_def, inc_eq, g_inc, der_inc]
  · obtain ⟨x, rfl⟩ : ∃ x, S'.toCl x = c := toCl_surjective _ _ c
    have h₁ := map_dvd W.g (W.der_of a x)
    have h₂ := W.der_of (V.act a) (V.conj.onG x)
    rw [V.kummer_act, ← V.conj.onCl_toCl, ← push_of, ← g_eq] at h₂
    simp only [map_sub, map_mul, map_natCast] at h₁
    simpa using h₁.sub h₂

variable {A Γ Δ : Type} [CommRing A] [PComplete p A] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ]
  [IsFiniteZpModule p Δ] (x : Pt A Γ Λ) (κ : Γ →ₜ* S'.LevelClassGroup)

def tw : Pt A Γ W.R := x.taylor.map (W.w.pull κ)

theorem tw_of (a) : W.tw x κ (of A a) = W.inc (x (of A a)) * W.w (of Λ (κ a)) := by
  simp [tw, Pt.map_apply, Pt.taylor_of, Pt.pull_apply, inc_eq, Pt.coe_chr]

theorem tw_algebraMap (a) : W.tw x κ (algebraMap A _ a) = W.inc (x (algebraMap A _ a)) := by
  simp [tw, Pt.map_apply, Pt.pull_apply, inc_eq]

theorem ret_tw (μ) : W.ret (W.tw x κ μ) = x μ := by simp [tw, Pt.map_apply, Pt.pull_apply, ret_eq, aug_push]

theorem tw_pull (φ : Δ →ₜ* Γ) : (W.tw x κ).pull φ = W.tw (x.pull φ) (κ.comp φ) := by
  rw [tw, tw, Pt.map_pull, Pt.taylor_pull, ← Pt.pull_pull]; rfl

theorem g_tw {φ : Γ →ₜ* Γ} (fix : x.pull φ = x) (comm : ∀ a, κ (φ a) = V.conj.onCl (κ a)) :
    (W.tw x κ).map (W.g : W.R →+* W.R) = (W.tw x κ).pull φ := by
  rw [tw_pull, fix, show κ.comp φ = V.conj.onCl.comp κ from ContinuousMonoidHom.ext comm, tw, tw, ← Pt.pull_pull]
  exact RingHom.ext fun _ => W.g_eq _

theorem der_tw (a : S'.U₀) {t g} (e : κ t = S'.toCl g) : (p : W.R) ∣ W.der a (W.tw x κ (of A t)) - (S'.kummerClass a g).val * W.tw x κ (of A t) := by
  convert (W.der_of a g).mul_left (W.inc (x (of A t))) using 1
  simp only [tw_of, e, Derivation.leibniz, der_inc, smul_eq_mul]; ring

theorem tw_one [Nontrivial Λ] (x : Pt O Γ Λ) (e : ∀ a, κ a = 1) : W.tw x κ = x.map W.inc :=
  Pt.ext_of_sub_mem (maximalIdeal _) (W.smooth.2.1 0) (fun μ => le_maximalIdeal (RingHom.ker_ne_top W.ret) (by simp [ret_tw, Pt.map_apply, ret_inc]))
    (by ext a; simp [Pt.coe_chr, tw_of, e, Pt.map_apply])

end Twists
end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
