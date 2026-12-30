import Gln.GaussianModel.Cohomology.Classes.BaseChange.Defs
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.TensorProduct

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology TensorProduct

variable {k K L : Type} [Field k] [Field K] [Field L] {X W : Variety k} {Y Z : Variety K} {Λ Λ' N U : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] [Ring U] [Algebra k U] {E F G : X.Rep Λ} {g : X.G}

variable (E g) in
def fromPart : E.Part g →ₗ[Λ] E := ⟨⟨Part.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (E g) in
def toPart : E →ₗ[Λ] E.Part g :=
  ⟨⟨fun m => ⟨_, E.proj_mem g m⟩, fun m n => Part.ext (map_add _ m n)⟩, fun r m => Part.ext (Mod.proj_hom (E.op r) g m)⟩

theorem induces_of_equiv (E : X.Rep Λ) (E' : Y.Rep Λ') {M M' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ' M'] {φ : Λ →+* Λ'}
    {j : M → M'} {u : E → E'} (h : Induces φ j) (e : M ≃+ E) (e' : M' ≃+ E') (s : ∀ r x, e (r • x) = E.act r (e x))
    (s' : ∀ r x, e' (r • x) = E'.act r (e' x)) (w : ∀ x, u (e x) = e' (j x)) : Induces φ u :=
  h.congr e.toAddMonoidHom e'.toAddMonoidHom e.bijective e'.bijective s s' w

namespace IsChange
variable {f : Map Y X} {f' : Map Z W} {φ : Λ →+* Λ'} {E' F' G' : Y.Rep Λ'} {u : E → E'} {v : F → F'} {w : G → G'}

@[elab_as_elim] theorem induction (c : IsChange f φ E E' u) {p : E' → Prop} (of : ∀ m, p (u m)) (act : ∀ r z, p z → p (E'.act r z))
    (add : ∀ y z, p y → p z → p (y + z)) (z) : p z := c.induces.induction of act add z

theorem proj (c : IsChange f φ E E' u) (g : X.G) (m : E) : E'.proj (f.deg g) (u m) = u (E.proj g m) :=
  E.proj_comm E'.toMod c.lin c.changes.bijective.1 (fun _ _ => c.mem) g m

theorem induced (c : IsChange f φ E E' u) (g : X.G) : IsInduced (c.part g) :=
  c.induces.retract _ (E.fromPart g) (E.toPart g) (E'.fromPart _) (E'.toPart _) (fun m => Part.ext (E.proj_of_mem m.2))
    (fun m => ⟨m.1, Part.ext (E'.proj_of_mem m.2)⟩) (fun _ => rfl) fun m => Part.ext (c.proj g m)

theorem exists_semilinear (c : IsChange f φ E E' u) (p : Map Z Y) [p.Linear] (T : Z.Rep Λ') (t : E → T) (add : ∀ m n, t (m + n) = t m + t n)
    (smul : ∀ (a : X.A) m, t (a • m) = p.ring (f.ring a) • t m) (act : ∀ r m, t (E.act r m) = T.act (φ r) (t m)) :
    ∃ q : E' →ₛₗ[p.ring] T, (∀ m, q (u m) = t m) ∧ (∀ r z, q (E'.act r z) = T.act r (q z)) ∧
      ((∀ g, ∀ m ∈ E.deg g, t m ∈ T.deg (p.deg (f.deg g))) → ∀ g, ∀ z ∈ E'.deg g, q z ∈ T.deg (p.deg g)) := by
  obtain ⟨σ, h, -⟩ := c.changes
  obtain ⟨q, hq⟩ := c.induces.exists_lift t add act
  have a (r z) : q (E'.act r z) = T.act r (q z) := q.map_smul r z
  have s : ∀ (b : Y.A) z, q (b • z) = p.ring b • q z := by
    refine h.induces.induction (fun b => ?_) (fun x b e z => ?_) (by simp +contextual [add_smul])
    · refine c.induction (fun m => by rw [← c.smul, hq, hq, smul]) (fun r z e => ?_) (by simp +contextual)
      rw [← (E'.act r).map_smul, a, a, e, map_smul]
    · rw [smul_assoc, q.map_smul_of_tower, e, ← smul_assoc]
      exact congrArg (· • q z) (map_smul p.alg x b).symm
  refine ⟨⟨q.toAddHom, s⟩, hq, a, fun mem => h.bijective.2.forall.2 fun g z hz => ?_⟩
  suffices ∀ z : E'.Part (f.deg g), q z.val ∈ T.deg (p.deg (f.deg g)) from this ⟨z, hz⟩
  exact (c.induced g).induces.induction (fun m => by simpa [hq] using mem g _ m.2) (fun r z m => by simpa [a] using T.act_mem r m)
    (by simp +contextual [add_mem])

theorem exists_lift (c : IsChange f φ E E' u) (F' : Y.Rep Λ') (t : E →ₛₗ[f.ring] F') (act : ∀ r m, t (E.act r m) = F'.act (φ r) (t m))
    (mem : ∀ g, ∀ m ∈ E.deg g, t m ∈ F'.deg (f.deg g)) : ∃ q : E' ⟶ F', ∀ m, q (u m) = t m :=
  let ⟨q, e, a, m⟩ := c.exists_semilinear (.id Y) F' t t.map_add t.map_smulₛₗ act
  ⟨⟨⟨q, m mem _ _⟩, a⟩, e⟩

theorem hom_ext (c : IsChange f φ E E' u) {p q : E' ⟶ F'} (e : ∀ m, p (u m) = q (u m)) : p = q :=
  Rep.hom_ext (c.induction e (by simp +contextual) (by simp +contextual))

theorem exists_hom (c : IsChange f φ E E' u) (d : IsChange f φ F F' v) (p : E ⟶ F) : ∃ q : E' ⟶ F', ∀ m, q (u m) = v (p m) :=
  c.exists_lift F' (d.lin.comp p.hom) (by simp [d.act]) fun _ _ h => d.mem (p.mod.map_mem h)

theorem exists_bijective (c : IsChange f φ E E' u) {v : E → F'} (d : IsChange f φ E F' v) : ∃ q : E' ⟶ F', Bijective q.hom ∧ ∀ m, q (u m) = v m :=
  (c.exists_hom d (𝟙 E)).imp fun q e => ⟨c.induces.bijective d.induces q.lin e, e⟩

theorem congr (c : IsChange f φ E E' u) (q : E' ⟶ F') (b : Bijective q.hom) {v : E → F'} (e : ∀ m, q (u m) = v m) : IsChange f φ E F' v :=
  ⟨c.changes, by simp [← e, c.smul], fun h => e _ ▸ q.mod.map_mem (c.mem h),
    c.induces.congr (.id E) q.hom.toAddMonoidHom bijective_id b (fun _ _ => rfl) q.comm fun m => (e m).symm⟩

theorem of_parts (c : f.Changes φ) (t : E →ₛₗ[f.ring] E')
    (H : ∀ g, ∃ j : E.Part g → E'.Part (f.deg g), Induces φ j ∧ ∀ m, t m.val = (j m).val) : IsChange f φ E E' t := by
  choose j i e using H
  obtain ⟨F', v, d⟩ := exists_change c E
  obtain ⟨q, hq⟩ := d.exists_lift E' t
    (fun r => E.induction (fun g m h => (e g (r • ⟨m, h⟩)).trans (by rw [(i g).smul, Part.val_smul, ← e])) (by simp +contextual))
    fun g m h => e g ⟨m, h⟩ ▸ Part.mem _
  have b : ∀ g, Bijective (q.part g) := c.bijective.2.forall.2 fun g =>
    (d.induced g).induces.bijective (i g) _ fun m => Part.ext ((hq _).trans (e g m))
  refine d.congr q ⟨(Mod.injective_iff _).2 fun g m h z => ?_, (Mod.surjective_iff _).2 fun g m h => mem_range_part.1 ((b g).2 ⟨m, h⟩)⟩ hq
  exact congrArg Part.val ((injective_iff_map_eq_zero _).1 (b g).1 ⟨m, h⟩ (Part.ext z))

theorem comp {V : Variety L} {Λ'' : Type} [Ring Λ''] [Algebra L Λ''] {f' : Map V Y} {ψ : Λ' →+* Λ''} {E'' : V.Rep Λ''} {u' : E' → E''}
    (c : IsChange f φ E E' u) (d : IsChange f' ψ E' E'' u') : IsChange (f.comp f') (ψ.comp φ) E E'' fun m => u' (u m) :=
  ⟨c.changes.comp d.changes, by simp [c.smul, d.smul], fun h => d.mem (c.mem h), c.induces.comp d.induces⟩

theorem twist (c : IsChange f φ E E' u) (g : X.G) : IsChange f φ (E.twist g) (E'.twist (f.deg g)) u :=
  ⟨c.changes, c.smul, fun h => E'.mem_of_eq (c.mem h) (map_add ..), c.induces⟩

theorem exists_pull (c : IsChange f φ E E' u) (d : f'.Changes φ) (p : Map W X) (p' : Map Z Y) [p.Linear] [p'.Linear] (e : p.comp f' = f.comp p') :
    ∃ v, IsChange f' φ (E.pull p) (E'.pull p') v ∧ ∀ m, v (p.toPull E m) = p'.toPull E' (u m) := by
  have ring (a) : f'.ring (p.ring a) = p'.ring (f.ring a) := congr(($e).ring a)
  have deg (a) : f'.deg (p.deg a) = p'.deg (f.deg a) := congr(($e).deg a)
  obtain ⟨T, v, d⟩ := exists_change d (E.pull p)
  obtain ⟨q, hq⟩ : ∃ q : E'.pull p' ⟶ T, ∀ m, q (p'.toPull E' (u m)) = v (p.toPull E m) := by
    obtain ⟨q, hq, a, m⟩ := c.exists_semilinear p' T (fun m => v (p.toPull E m)) (fun _ _ => by rw [map_add, d.add])
      (fun _ _ => by rw [map_smulₛₗ, d.smul, ring]) fun r m => d.act r (p.toPull E m)
    refine ⟨⟨p'.pullDesc _ _ q (m fun g m h => deg g ▸ d.mem (p.toPull_mem h)), fun r => ?_⟩, fun m => (p'.descLin_toPull q _).trans (hq m)⟩
    refine DFunLike.congr_fun (f := p'.descLin q ∘ₗ (E'.pull p').act r) (g := T.act r ∘ₗ p'.descLin q) (Map.Pull.ext _ fun m => ?_)
    exact (p'.descLin_toPull q (E'.act r m)).trans (by simp [a])
  obtain ⟨t, ht⟩ : ∃ t : p.Pull E →ₛₗ[f'.ring] p'.Pull E', ∀ m, t (p.toPull E m) = p'.toPull E' (u m) := by
    let _ := Module.compHom (p'.Pull E') f'.ring
    let s : E →ₛₗ[p.ring] p'.Pull E' := ⟨⟨fun m => p'.toPull E' (u m), by simp [c.add]⟩, fun a m =>
      show p'.toPull E' (u _) = f'.ring (p.ring a) • p'.toPull E' (u m) by rw [c.smul, map_smulₛₗ, ring]⟩
    exact ⟨⟨(p.descLin s).toAddHom, (p.descLin s).map_smul⟩, p.descLin_toPull s⟩
  obtain ⟨s, hs, a, -⟩ := d.exists_semilinear (.id Z) (E'.pull p') t t.map_add t.map_smulₛₗ fun r x =>
    show t (p.pullLin (E.act r) x) = p'.pullLin (E'.act (φ r)) (t x) from
      Map.Pull.induction p (by simp [ht, c.act]) (by simp +contextual) (by simp +contextual) x
  have sa (x y) : s (x + y) = s x + s y := s.map_add x y
  have ss (b : Z.A) (x) : s (b • x) = b • s x := s.map_smulₛₗ b x
  have qt (x) : q (t x) = v x := Map.Pull.induction p (fun m => by rw [ht, hq]) (fun _ _ a b => by rw [map_add, map_add, a, b, d.add])
    (fun _ _ a => by rw [map_smulₛₗ, map_smul, a, d.smul]) x
  have b : Bijective q.hom := by
    refine bijective_iff_has_inverse.2 ⟨s, fun x => show s (q x) = x from ?_, fun x => show q (s x) = x from ?_⟩
    · refine Map.Pull.induction p' ?_ (fun _ _ a b => by rw [map_add, sa, a, b]) (fun _ _ a => by rw [map_smul, ss, a]) x
      exact c.induction (fun m => by rw [hq, hs, ht]) (fun r z h => by rw [← act_toPull, q.comm, a, h]) fun _ _ a b => by rw [map_add, map_add, sa, a, b]
    · exact d.induction (fun x => by rw [hs, qt]) (fun r z h => by rw [a, q.comm, h]) (fun _ _ a b => by rw [sa, map_add, a, b]) x
  refine ⟨t, d.congr (isoOfBijective q b).inv (bijective_iso (isoOfBijective q b).symm) fun x => ?_, ht⟩
  exact qt x ▸ congr($((isoOfBijective q b).hom_inv_id).mod.hom (t x))

theorem exists_push (c : IsChange f φ E E' u) (d : f'.Changes φ) (p : Map X W) (p' : Map Y Z) [p.Linear] [p'.Linear] (e : p.comp f = f'.comp p') :
    ∃ v, IsChange f' φ (E.push p) (E'.push p') v ∧ ∀ m, p'.fromPush E'.toMod (v m) = u (p.fromPush E.toMod m) := by
  let s : p.push E.toMod →ₛₗ[(p.comp f).ring] E' := ⟨⟨fun m => u (p.fromPush _ m), by simp [c.add]⟩, by simp [c.smul]⟩
  let i := f'.pushComp p' E'.toMod e.symm
  let l := (p.comp f).pushLift E'.toMod _ s fun _ _ h => c.mem (p.fromPush_mem h)
  obtain ⟨t, tm, ht⟩ : ∃ t : p.push E.toMod →ₛₗ[f'.ring] p'.push E'.toMod,
      (∀ {g m}, m ∈ (p.push E.toMod).deg g → t m ∈ (p'.push E'.toMod).deg (f'.deg g)) ∧ ∀ m, p'.fromPush E'.toMod (t m) = u (p.fromPush E.toMod m) :=
    ⟨(f'.fromPush _).comp (l ≫ i.inv).hom, fun h => f'.fromPush_mem ((l ≫ i.inv).map_mem h), fun m => (f'.fromPush_pushComp p' _ e.symm _).symm.trans <|
      (congrArg _ (Mod.hom_inv_apply i (l m))).trans (Map.fromPush_pushLift ..)⟩
  refine ⟨t, of_parts (E := E.push p) (E' := E'.push p') d t fun g => ?_, ht⟩
  let a := E.pushPart p g
  let b := E'.pushPart p' (f'.deg g) ≪≫ₗ E'.partCongr (show p'.deg (f'.deg g) = f.deg (p.deg g) from congr(($e).deg g).symm)
  refine ⟨fun m => b.symm (c.part _ (a m)), (c.induced _).induces.congr a.symm.toAddMonoidHom b.symm.toAddMonoidHom a.symm.bijective b.symm.bijective
    a.symm.map_smul b.symm.map_smul (by simp), fun m => ?_⟩
  exact p'.push_eq (tm m.2) (b.symm _).mem ((ht _).trans (congrArg Part.val (b.apply_symm_apply (c.part _ (a m)))).symm)

end IsChange

theorem exists_change_times {f : Map Y X} {φ : Λ →+* Λ'} {σ : k →+* K} (h : f.Ground σ) (e : ∀ c, φ (algebraMap k Λ c) = algebraMap K Λ' (σ c))
    (M : X.Mod) (M' : Y.Mod) (i : M →ₛₗ[f.ring] M') (mem : ∀ g, ∀ m ∈ M.deg g, i m ∈ M'.deg (f.deg g)) (hi : Induces σ i)
    {V V' : Type} [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] [AddCommGroup V'] [Module K V'] [Module Λ' V'] [IsScalarTower K Λ' V']
    {j : V → V'} (hj : Induces φ j) : ∃ v, IsChange f φ (M.times Λ V) (M'.times Λ' V') v ∧ ∀ m x, v (m ⊗ₜ x) = i m ⊗ₜ j x := by
  have s (a : k) (x : V) : j (a • x) = σ a • j x := by rw [← algebraMap_smul Λ, hj.smul, e, algebraMap_smul]
  obtain ⟨t, it, ht⟩ := hj.tensor hi s
  obtain ⟨v, hv⟩ : ∃ v : M ⊗[k] V →+ M' ⊗[K] V', ∀ m x, v (m ⊗ₜ x) = i m ⊗ₜ j x :=
    ⟨(TensorProduct.map (σ₁₂ := σ) ⟨⟨i, hi.add⟩, hi.smul⟩ ⟨⟨j, hj.add⟩, s⟩).toAddMonoidHom, fun _ _ => rfl⟩
  refine ⟨v, ⟨⟨σ, h, e⟩, fun a x => ?_, fun hx => ?_, ?_⟩, hv⟩
  · exact x.inductionOn (by simp [smul_tmul', hv]) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  · exact Mod.times_induction hx (fun m hm x => hv m x ▸ Mod.tmul_mem_times (mem _ m hm) _) fun _ _ a b => by rw [map_add]; exact add_mem a b
  · refine induces_of_equiv (M.times Λ V) (M'.times Λ' V') it (TensorProduct.comm k V M).toAddEquiv (TensorProduct.comm K V' M').toAddEquiv (fun r x => ?_) (fun r x => ?_) fun x => ?_
    · exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]
    · exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]
    · exact x.inductionOn (fun _ _ => by rw [ht]; exact hv ..) fun _ _ a b => by simp only [it.add, map_add, a, b]

namespace IsMap
variable {φ : Λ →ₐ[k] N} {E' F' G' : X.Rep N} {u : E.toMod ⟶ E'.toMod} {v : F.toMod ⟶ F'.toMod} {w : G.toMod ⟶ G'.toMod}

theorem of_change {t : E → E'} (c : IsChange (.id X) (φ : Λ →+* N) E E' t) (e : ∀ p : E.toMod ⟶ E'.toMod, ⇑p.hom = t → p = u) : IsMap φ E E' u :=
  e ⟨c.lin, c.mem⟩ rfl ▸ ⟨c.induces⟩

theorem induced (c : IsMap φ E E' u) (g : X.G) : IsInduced (c.part g) := c.change.induced g

theorem of_parts (act : ∀ r m, u (E.act r m) = E'.act (φ r) (u m)) (H : ∀ g, IsInduced (semiPart φ E E' u act g)) : IsMap φ E E' u :=
  ⟨(IsChange.of_parts (X.changes_id φ) u.hom fun g => ⟨_, (H g).induces, fun _ => rfl⟩).induces⟩

theorem hom_ext (c : IsMap φ E E' u) {p q : E' ⟶ F'} (e : ∀ m, p (u m) = q (u m)) : p = q := c.change.hom_ext e

theorem exists_lift (c : IsMap φ E E' u) (F' : X.Rep N) (p : E.toMod ⟶ F'.toMod) (act : ∀ r m, p (E.act r m) = F'.act (φ r) (p m)) :
    ∃ q : E' ⟶ F', ∀ m, q (u m) = p m := c.change.exists_lift F' p.hom act fun _ _ => p.map_mem

theorem exists_hom (c : IsMap φ E E' u) (d : IsMap φ F F' v) (p : E ⟶ F) : ∃ q : E' ⟶ F', ∀ m, q (u m) = v (p m) := c.change.exists_hom d.change p

theorem iso (c : IsMap φ E E' u) : Nonempty (E.map φ ≅ E') := let ⟨q, b, _⟩ := (E.isMap φ).change.exists_bijective c.change; ⟨isoOfBijective q b⟩

theorem comp {ψ : N →ₐ[k] U} {E'' : X.Rep U} {u'} (c : IsMap φ E E' u) (d : IsMap ψ E' E'' u') : IsMap (ψ.comp φ) E E'' (u ≫ u') :=
  ⟨c.induces.comp d.induces⟩

variable (E) in
protected theorem id : IsMap (.id k Λ) E E (𝟙 _) := ⟨(IsInduced.of_bijective (j := (.id : E →ₗ[Λ] E)) surjective_id bijective_id).induces⟩

theorem conj (c : IsMap φ E E' u) {ψ : Λ →ₐ[k] N} (θ : Nˣ) (e : ∀ r, θ * φ r = ψ r * θ) : IsMap ψ E E' (u ≫ E'.op θ) := ⟨c.induces.conj θ e⟩

theorem twist (c : IsMap φ E E' u) (g : X.G) : IsMap φ (E.twist g) (E'.twist g) (Mod.twistMap u g) := ⟨c.induces⟩

theorem tensor (c : IsMap φ E E' u) (V : X.Mod) : IsMap φ (E.tensor V) (E'.tensor V) (Mod.tensorMap u (𝟙 V)) := by
  obtain ⟨t, it, ht⟩ := c.induces.tensor (IsInduced.of_bijective (j := (.id : V →ₗ[X.A] V)) surjective_id bijective_id).induces u.hom.map_smul
  refine ⟨induces_of_equiv _ _ it (.refl _) (.refl _) (fun r x => ?_) (fun r x => ?_) fun x => ?_⟩
  · exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  · exact x.inductionOn (fun _ _ => rfl) fun _ _ a b => by simp only [smul_add, map_add, a, b]
  · exact x.inductionOn (fun _ _ => (ht ..).symm) fun _ _ a b => by simp only [it.add, map_add, a, b]

theorem pull (c : IsMap φ E E' u) (f : Map W X) [f.Linear] : IsMap φ (E.pull f) (E'.pull f) (f.pullMap u) :=
  let ⟨_, d, e⟩ := c.change.exists_pull (W.changes_id φ) f f rfl
  of_change d fun _ h => f.pull_ext fun m => (congrFun h _).trans (e m)

theorem push (c : IsMap φ E E' u) (f : Map X W) [f.Linear] : IsMap φ (E.push f) (E'.push f) (f.pushMap u) :=
  let ⟨_, d, e⟩ := c.change.exists_push (W.changes_id φ) f f rfl
  of_change d fun _ h => f.push_ext fun m => by subst h; exact (e m).trans (f.fromPush_pushMap u m).symm

theorem times (M : X.Mod) {V V' : Type} [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V] [AddCommGroup V'] [Module k V']
    [Module N V'] [IsScalarTower k N V'] (j : V →ₗ[k] V') (hj : Induces (φ : Λ →+* N) j) : IsMap φ (M.times Λ V) (M.times N V') (Mod.copiesMap (𝟙 M) j) :=
  let ⟨_, d, e⟩ := exists_change_times (φ := (φ : Λ →+* N)) X.ground_id φ.commutes M M (LinearMap.id (R := X.A)) (fun _ _ => id)
    (IsInduced.of_bijective (j := (.id : M →ₗ[k] M)) surjective_id bijective_id).induces hj
  of_change d fun _ h => Mod.hom_injective (AlgebraTensorModule.ext fun m x => (congrFun h _).trans (e m x))

variable (p : E ⟶ F) (q : F ⟶ G) (p' : E' ⟶ F') (q' : F' ⟶ G')

theorem ker [RegularRing Λ] (b : IsMap φ F F' v) (c : IsMap φ G G' w) (s : ∀ m, p' (u m) = v (p m)) (t : ∀ m, q' (v m) = w (q m))
    (i : Injective p.hom) (e : Exact p.hom q.hom) (i' : Injective p'.hom) (e' : Exact p'.hom q'.hom) : IsMap φ E E' u :=
  ⟨b.induces.ker (p := p.lin) (q := q.lin) (p' := p'.lin) (q' := q'.lin) c.induces s t i e i' e'⟩

theorem coker (a : IsMap φ E E' u) (b : IsMap φ F F' v) (s : ∀ m, p' (u m) = v (p m)) (t : ∀ m, q' (v m) = w (q m))
    (e : Exact p.hom q.hom) (o : Surjective q.hom) (e' : Exact p'.hom q'.hom) (o' : Surjective q'.hom) : IsMap φ G G' w :=
  ⟨a.induces.coker (p := p.lin) (q := q.lin) (p' := p'.lin) (q' := q'.lin) b.induces s t e o e' o'⟩

end IsMap
end RamanujanBound.Variety.Rep
