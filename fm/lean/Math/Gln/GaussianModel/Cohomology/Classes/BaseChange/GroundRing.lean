import Gln.GaussianModel.Cohomology.Classes.BaseChange.Induced
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage

noncomputable section
namespace RamanujanBound.Variety
open GaussianCohomology Function TensorProduct

variable {k K L : Type} [CommRing k] [CommRing K] [CommRing L] {X Y : Variety k} {X' Y' : Variety K} {X'' : Variety L} {σ : k →+* K} {τ : K →+* L}
  {f : Map X' X} {g : Map Y' Y} {f' : Map X'' X'} {Λ Λ' Λ'' : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ'] [Ring Λ''] [Algebra L Λ'']

structure Map.Ground (f : Map X' X) (σ : k →+* K) : Prop where
  induces : Induces σ f.ring
  bijective : Bijective f.deg
  irr_le : X.irr.map f.ring ≤ X'.irr.radical

def Map.Changes (f : Map X' X) (φ : Λ →+* Λ') : Prop := ∃ σ, f.Ground σ ∧ ∀ c, φ (algebraMap k Λ c) = algebraMap K Λ' (σ c)

variable (X) in
theorem ground_id : (Map.id X).Ground (.id k) :=
  ⟨(IsInduced.of_bijective (j := (.id : X.A →ₗ[k] X.A)) surjective_id bijective_id).induces, bijective_id, (Ideal.map_id X.irr).le.trans Ideal.le_radical⟩

variable (X) in
theorem changes_id {N : Type} [Ring N] [Algebra k N] (φ : Λ →ₐ[k] N) : (Map.id X).Changes (φ : Λ →+* N) := ⟨_, X.ground_id, φ.commutes⟩

variable (X K) in
theorem ground_extend [Algebra k K] : (X.extendMap K).Ground (algebraMap k K) := by
  suffices Induces (algebraMap k K) fun a : X.A => (1 : K) ⊗ₜ[k] a from ⟨this, bijective_id, Ideal.le_radical⟩
  refine .of_universal (tmul_add _) (by simp) (fun T _ _ v => ?_) fun _ _ e => by ext; exact e _
  let _ := Module.compHom T (algebraMap k K)
  have : IsScalarTower k K T := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨LinearMap.liftBaseChange (R := k) K ⟨v.toAddHom, v.map_smulₛₗ⟩, fun _ => one_smul K _⟩

namespace Map.Ground

theorem commutes (h : f.Ground σ) (c : k) : f.ring (algebraMap k X.A c) = algebraMap K X'.A (σ c) := h.induces.commutes c

@[elab_as_elim] theorem deg_induction (h : f.Ground σ) {P : X'.A → Prop} {d : X.G} {b : X'.A} (hb : b ∈ X'.deg (f.deg d))
    (of : ∀ a ∈ X.deg d, P (f.ring a)) (smul : ∀ (c : K) b, P b → P (c • b)) (add : ∀ a b, P a → P b → P (a + b)) : P b := by
  suffices ∀ b : X'.A, P (X'.O.proj (f.deg d) b) from X'.O.proj_of_mem hb ▸ this b
  refine h.induces.induction (fun a => ?_) (by simp +contextual [smul]) (by simp +contextual [add])
  rw [X.O.proj_comm X'.O f.ring h.bijective.1 fun _ _ => f.map_mem]
  exact of _ (X.O.proj_mem ..)

theorem radical_map (h : f.Ground σ) {B : Type} [CommRing B] (q : X'.A →+* B) : (X.irr.map (q.comp f.ring)).radical = (X'.irr.map q).radical := by
  rw [← Ideal.map_map]
  exact le_antisymm (Ideal.radical_le_radical_iff.2 ((Ideal.map_mono h.irr_le).trans (Ideal.map_radical_le _)))
    (Ideal.radical_le_radical_iff.2 ((Ideal.map_mono f.irr_le).trans (Ideal.map_radical_le _)))

theorem comp (h : f.Ground σ) (h' : f'.Ground τ) : (f.comp f').Ground (τ.comp σ) :=
  ⟨h.induces.comp h'.induces, h'.bijective.comp h.bijective,
    Ideal.le_radical.trans ((h.radical_map f'.ring).trans_le (Ideal.radical_le_radical_iff.2 h'.irr_le))⟩

theorem of_comp (h : f.Ground σ) (h' : (f.comp f').Ground (τ.comp σ)) (e : ∀ c, f'.ring (algebraMap K X'.A c) = algebraMap L X''.A (τ c)) :
    f'.Ground τ :=
  ⟨(h.induces.of_comp (ψ := τ) ⟨⟨f'.ring, map_add _⟩, by simp [Algebra.smul_def, e]⟩ h'.induces).induces, (Bijective.of_comp_iff f'.deg h.bijective).1 h'.bijective,
    Ideal.le_radical.trans ((h.radical_map f'.ring).symm.trans_le (Ideal.radical_le_radical_iff.2 h'.irr_le))⟩

theorem exists_lift (h : f.Ground σ) (τ : K →+* L) (p : Map X'' X) (e : ∀ c, p.ring (algebraMap k X.A c) = algebraMap L X''.A (τ (σ c))) :
    ∃ q : Map X'' X', f.comp q = p ∧ ∀ c, q.ring (algebraMap K X'.A c) = algebraMap L X''.A (τ c) := by
  obtain ⟨w, hw, s⟩ : ∃ w : X'.A →+* X''.A, (∀ a, w (f.ring a) = p.ring a) ∧ ∀ c, w (algebraMap K X'.A c) = algebraMap L X''.A (τ c) := by
    let _ := ((algebraMap L X''.A).comp τ).toAlgebra
    obtain ⟨w, hw⟩ := h.induces.exists_algHom p.ring e
    exact ⟨w, hw, w.commutes⟩
  obtain ⟨d, hd⟩ : ∃ d : X'.G →+ X''.G, ∀ a, d (f.deg a) = p.deg a :=
    let e := AddEquiv.ofBijective _ h.bijective; ⟨p.deg.comp e.symm.toAddMonoidHom, fun a => congrArg p.deg (e.symm_apply_apply a)⟩
  have r : w.comp f.ring = p.ring := RingHom.ext hw
  refine ⟨⟨w, d, fun {l b} hb => ?_, by rw [← h.radical_map, r]; exact p.irr_le⟩, Map.ext r (AddMonoidHom.ext hd), s⟩
  obtain ⟨l, rfl⟩ := h.bijective.2 l
  refine h.deg_induction hb (fun a ha => by rw [hw, hd]; exact p.map_mem ha) (fun c b m => ?_) (by simp +contextual [add_mem])
  rw [Algebra.smul_def, map_mul, s, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ m

theorem ext (h : f.Ground σ) {p q : Map X'' X'} (e : f.comp p = f.comp q) (s : ∀ c, p.ring (algebraMap K X'.A c) = q.ring (algebraMap K X'.A c)) :
    p = q := Map.ext (h.induces.ringHom_ext (fun a => congr(($e).ring a)) s) (AddMonoidHom.ext (h.bijective.2.forall.2 fun a => congr(($e).deg a)))

theorem exists_ground (h : f.Ground σ) (τ : K →+* L) {p : Map X'' X} (h' : p.Ground (τ.comp σ)) : ∃ q : Map X'' X', f.comp q = p ∧ q.Ground τ :=
  let ⟨q, e, s⟩ := h.exists_lift τ p h'.commutes; ⟨q, e, h.of_comp (e ▸ h') s⟩

theorem exists_prod (h : f.Ground σ) (h' : g.Ground σ) : ∃ p : Map (X'.prod Y') (X.prod Y),
    p.Ground σ ∧ (X.fst Y).comp p = f.comp (X'.fst Y') ∧ (X.snd Y).comp p = g.comp (X'.snd Y') := by
  obtain ⟨t, i, ht⟩ : ∃ t : X.A ⊗[k] Y.A →+* X'.A ⊗[K] Y'.A, Induces σ t ∧ ∀ a b, t (a ⊗ₜ b) = f.ring a ⊗ₜ g.ring b := by
    obtain ⟨t, i, ht⟩ := h.induces.tensor h'.induces h.induces.smul
    refine ⟨.mk' ⟨⟨t, by simp [Algebra.TensorProduct.one_def, ht]⟩, fun x y => show t _ = t x * t y from ?_⟩ i.add, i, ht⟩
    exact x.inductionOn (fun _ _ => y.inductionOn (by simp [ht]) (by simp +contextual [mul_add, i.add])) (by simp +contextual [add_mul, i.add])
  let r : (X.prod Y).A →+* (X'.prod Y').A := t
  have a : r.comp (X.fst Y).ring = (X'.fst Y').ring.comp f.ring := RingHom.ext fun a => (ht a 1).trans (by rw [map_one]; rfl)
  have b : r.comp (X.snd Y).ring = (X'.snd Y').ring.comp g.ring := RingHom.ext fun a => (ht 1 a).trans (by rw [map_one]; rfl)
  have e : ((X.prod Y).irr.map r).radical = (X'.prod Y').irr.radical := by
    change ((X.irr.map (X.fst Y).ring * Y.irr.map (X.snd Y).ring).map r).radical = (X'.irr.map (X'.fst Y').ring * Y'.irr.map (X'.snd Y').ring).radical
    rw [Ideal.map_mul, Ideal.radical_mul, Ideal.radical_mul, Ideal.map_map, Ideal.map_map, a, b, h.radical_map, h'.radical_map]
  refine ⟨⟨r, f.deg.prodMap g.deg, fun {d x} m => ?_, Ideal.le_radical.trans e.ge⟩,
    ⟨i, h.bijective.prodMap h'.bijective, Ideal.le_radical.trans e.le⟩,
    Map.ext a (AddMonoidHom.ext fun _ => Prod.ext rfl g.deg.map_zero), Map.ext b (AddMonoidHom.ext fun _ => Prod.ext f.deg.map_zero rfl)⟩
  exact prod_induction (C := fun x => t x ∈ Submodule.map₂ (TensorProduct.mk K _ _) (X'.deg (f.deg d.1)) (Y'.deg (g.deg d.2))) m
    (fun a ha b hb => ht a b ▸ Submodule.apply_mem_map₂ _ (f.map_mem ha) (g.map_mem hb)) fun _ _ a b => by rw [map_add]; exact add_mem a b

def prodMap (h : f.Ground σ) (h' : g.Ground σ) : Map (X'.prod Y') (X.prod Y) := (h.exists_prod h').choose

theorem prod (h : f.Ground σ) (h' : g.Ground σ) : (h.prodMap h').Ground σ := (h.exists_prod h').choose_spec.1
@[simp] theorem fst_prodMap (h : f.Ground σ) (h' : g.Ground σ) : (X.fst Y).comp (h.prodMap h') = f.comp (X'.fst Y') := (h.exists_prod h').choose_spec.2.1
@[simp] theorem snd_prodMap (h : f.Ground σ) (h' : g.Ground σ) : (X.snd Y).comp (h.prodMap h') = g.comp (X'.snd Y') := (h.exists_prod h').choose_spec.2.2

theorem exists_cut (h : f.Ground σ) (I : Ideal X.A) (J : Ideal X'.A) [X.Homog I] [X'.Homog J] (e : I.map f.ring = J) :
    ∃ p : Map (X'.cut J) (X.cut I), p.Ground σ ∧ (X.cutMap I).comp p = f.comp (X'.cutMap J) := by
  have l : I ≤ J.comap f.ring := Ideal.map_le_iff_le_comap.1 e.le
  let p := (f.comp (X'.cutMap J)).toCut I fun a m => Ideal.Quotient.eq_zero_iff_mem.2 (l m)
  suffices Induces σ (Ideal.quotientMap J f.ring l) from
    ⟨p, ⟨this, h.bijective, (Ideal.map_map (X.cutMap I).ring p.ring).trans_le (Ideal.le_radical.trans (h.radical_map (X'.cutMap J).ring).le)⟩, rfl⟩
  refine .of_universal (map_add _) (fun c => Ideal.Quotient.mk_surjective.forall.2 fun a => congrArg (Ideal.Quotient.mk J) (h.induces.smul c a))
    (fun T _ _ v => ?_) fun _ _ w =>
      (LinearMap.cancel_right (g := (Ideal.Quotient.mkₐ K J).toLinearMap) Ideal.Quotient.mk_surjective).1 (h.induces.hom_ext fun a => w (Ideal.Quotient.mk I a))
  obtain ⟨w, hw⟩ := h.induces.exists_lift (fun a => v (Ideal.Quotient.mk I a)) (by simp) fun c a => v.map_smulₛₗ c (Ideal.Quotient.mk I a)
  have z (x) (m : x ∈ I.map f.ring) : ∀ b, w (b * x) = 0 := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨x, m, rfl⟩ := m
      exact h.induces.induction (fun a => by rw [← map_mul, hw, Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_left a m), map_zero])
        (by simp +contextual) (by simp +contextual [add_mul])
    | zero => simp
    | add _ _ _ _ a b => simp [mul_add, a, b]
    | smul _ _ _ a => simp [← mul_assoc, a]
  exact ⟨(J.restrictScalars K).liftQ w fun x m => by simpa using z x (e.ge m) 1, Ideal.Quotient.mk_surjective.forall.2 hw⟩

theorem toPull (h : f.Ground σ) (M : X.Mod) : Induces σ (f.toPull M) := by
  let _ := f.ring.toAlgebra
  have : SMulCommClass X.A K X'.A := ⟨fun a c b => mul_smul_comm c (f.ring a) b⟩
  obtain ⟨t, i, ht⟩ := h.induces.tensor (IsInduced.of_bijective (j := (.id : M →ₗ[X.A] M)) surjective_id bijective_id).induces f.ring.map_mul
  refine i.congr (N' := f.Pull M) (TensorProduct.lid X.A M).toAddMonoidHom (.id (X'.A ⊗[X.A] M)) (TensorProduct.lid X.A M).bijective bijective_id
    ((TensorProduct.lid X.A M).map_smul_of_tower) (fun c x => (algebraMap_smul X'.A c x).symm) fun x => ?_
  obtain ⟨m, rfl⟩ := (TensorProduct.lid X.A M).symm.surjective x
  exact (congrArg (f.toPull M) (one_smul X.A m)).trans ((ht 1 m).trans (congrArg (· ⊗ₜ[X.A] m) f.ring.map_one)).symm

theorem changes (h : f.Ground σ) (φ : Λ →+* Λ') (e : ∀ c, φ (algebraMap k Λ c) = algebraMap K Λ' (σ c)) : f.Changes φ := ⟨σ, h, e⟩

theorem changes_alg [Algebra k K] [Algebra k Λ'] [IsScalarTower k K Λ'] (h : f.Ground (algebraMap k K)) (φ : Λ →ₐ[k] Λ') :
    f.Changes (φ : Λ →+* Λ') := ⟨_, h, fun c => (φ.commutes c).trans (IsScalarTower.algebraMap_apply ..)⟩

end Map.Ground

namespace Map.Changes
variable {φ : Λ →+* Λ'} {ψ : Λ' →+* Λ''}

theorem bijective : f.Changes φ → Bijective f.deg := fun ⟨_, h, _⟩ => h.bijective
theorem irr_le : f.Changes φ → X.irr.map f.ring ≤ X'.irr.radical := fun ⟨_, h, _⟩ => h.irr_le

theorem comp (h : f.Changes φ) (h' : f'.Changes ψ) : (f.comp f').Changes (ψ.comp φ) :=
  let ⟨_, a, e⟩ := h; let ⟨_, b, e'⟩ := h'; ⟨_, a.comp b, by simp [e, e']⟩

end Map.Changes
end RamanujanBound.Variety
