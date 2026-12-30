import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.TorIndependence
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct Tor RightExact

variable {k : Type} [Field k] {X Y X' : Variety k} {l : List X.Form} {V : X.Mod}

instance homog_ofList_forms (l : List X.Form) : X.Homog (.ofList (l.map Form.val)) :=
  X.homog_span fun _ h => let ⟨s, _, e⟩ := List.mem_map.1 h; ⟨_, e ▸ s.mem⟩

theorem RightExact.acyclic_quot (T : X.RightExact Y) (tw : ∀ {U} (M : X.Mod) d, T.Acyclic U (M.twist d) ↔ T.Acyclic U M)
    (r : X.RegularSeq X.A (l.map Form.val)) (P : Y.Point → Ideal X.A → List X.Form → Prop)
    (start : ∀ y, T.pt y ∈ X.zeros (.ofList (l.map Form.val)) → P y ⊥ l)
    (step : ∀ y I [X.Homog I] s l, P y I (s :: l) → Y.InjOn {y} (T.map ((X.O.quot I).mul s)).hom ∧ P y (I ⊔ .span {s.val}) l) :
    T.Acyclic .univ (X.O.quot (Ideal.ofList (l.map Form.val))) := fun i => Set.disjoint_left.2 fun y _ m => by
  have z := supp_quot_ring.le (T.supp_tor _ _ m)
  suffices ∀ (l : List X.Form) (I J : Ideal X.A) [X.Homog I] [X.Homog J], I ⊔ .ofList (l.map Form.val) = J → T.Acyclic {y} (X.O.quot I) →
      SeqAt (T.pt y).ideal.primeCompl X.A I (l.map Form.val) → P y I l → T.Acyclic {y} (X.O.quot J) from
    Set.disjoint_left.1 (this l ⊥ _ (bot_sup_eq _) (acyclic_of_flat (.of_linearEquiv (Submodule.quotEquivOfEqBot (⊥ : Ideal X.A) rfl)))
      (regularSeq_iff_seqAt.1 r _ z) (start y z) i) rfl m
  intro l
  induction l with
  | nil => intro I J _ _ e a _ _; obtain rfl : I = J := (by simpa using e); exact a
  | cons s l ih =>
    intro I J _ _ e a r p
    refine ih (I ⊔ .span {s.val}) J (by simpa [sup_assoc] using e) ((tw _ s.deg).1 ?_) r.2 (step y I s l p).2
    refine a.near_cokernel (S := {T.pt y}) (v := Mod.twistMap (Mod.quotMap (𝟙 X.O) I (I ⊔ Ideal.span {s.val}) le_sup_left) s.deg) ((tw _ s.deg).2 a)
      ⟨injOn_iff.2 ?_, I.mkQ_surjective.forall.2 fun a => ?_, (Submodule.mkQ_surjective _).forall.2 fun a => ⟨I.mkQ a, rfl⟩⟩ (step y I s l p).1 (by simp)
    · rintro _ rfl
      exact I.mkQ_surjective.forall.2 fun a z => (regAt_ring.1 r.1 a ((Submodule.Quotient.mk_eq_zero I).1 z)).imp
        fun _ h => ⟨h.1, (Submodule.Quotient.mk_eq_zero I).2 h.2⟩
    · refine (Submodule.Quotient.mk_eq_zero (I ⊔ Ideal.span {s.val}) (x := a)).trans ?_
      rw [sup_comm, Ideal.mem_span_singleton_sup, Set.mem_range, I.mkQ_surjective.exists]
      refine exists_congr fun b => .trans ⟨?_, fun h => ⟨_, neg_mem h, by ring⟩⟩ (Submodule.Quotient.eq I (x := s.val * b) (y := a)).symm
      rintro ⟨c, h, rfl⟩; simpa [mul_comm]

theorem RegularSeq.acyclic_tensor (r : X.RegularSeq X.A (l.map Form.val)) (h : X.RegularSeq V (l.map Form.val)) :
    V.rightExact.Acyclic .univ (X.O.quot (Ideal.ofList (l.map Form.val))) := by
  refine V.rightExact.acyclic_quot (fun M d => forall_congr' fun i => ((M.twist_tor V d _).mono (Set.subset_univ _)).disjoint_iff) r
    (fun x I l => SeqAt x.ideal.primeCompl V I (l.map Form.val)) (regularSeq_iff_seqAt.1 h) fun x I _ s l p => ⟨?_, p.2⟩
  change X.InjOn {x} ((LinearMap.lsmul X.A (X.A ⧸ I) s.val).rTensor V)
  rw [show (LinearMap.lsmul X.A (X.A ⧸ I) s.val).rTensor V = LinearMap.lsmul X.A _ s.val from ext' fun _ _ => rfl]
  simpa [injOn_iff_regAt, regAt_equiv (quotTensorEquivQuotSMul V I), regAt_quot] using p.1

theorem RegularSeq.acyclic_pull (r : X.RegularSeq X.A (l.map Form.val)) {f : Map Y X} (h : Y.RegularSeq Y.A (l.map fun s => f.ring s.val)) :
    f.Acyclic .univ (X.O.quot (Ideal.ofList (l.map Form.val))) := by
  refine f.rightExact.acyclic_quot (fun M d => ⟨fun a => f.acyclic_of_equiv a (.refl _ _), fun a => f.acyclic_of_equiv a (.refl _ _)⟩) r
    (fun y I l => SeqAt y.ideal.primeCompl Y.A (I.map f.ring) (l.map fun s => f.ring s.val)) (fun y z => ?_)
    fun y I _ s l p => ⟨?_, by simpa [Ideal.map_sup, Ideal.map_span] using p.2⟩
  · rw [Ideal.map_bot]
    exact regularSeq_iff_seqAt.1 h y (by simpa [comp_def] using f.le_pt.1 z)
  change Y.InjOn {y} (f.pullLin (LinearMap.lsmul X.A (X.A ⧸ I) s.val))
  rw [show f.pullLin (LinearMap.lsmul X.A (X.A ⧸ I) s.val) = LinearMap.lsmul Y.A _ (f.ring s.val) from Map.Pull.ext _ (by simp), injOn_iff_regAt]
  rintro _ rfl
  refine (regAt_equiv (Mod.equiv (f.pullQuot X.O I (I.map f.ring • ⊤) (by simpa using f.span_smul_top X.A I)))).2 (regAt_quot.2 ?_)
  exact (sup_bot_eq (I.map f.ring)).symm ▸ (regAt_equiv (Mod.equiv f.pullStructureSheafIso)).2 p.1

namespace Map
variable {f : Map Y X} {g : Map X' X} {M N : Y.Mod} {u : M ⟶ N} {I : Ideal X.A}

theorem injOn_of_push (H : ∀ (y : Y.Point) d, ∃ a, f.deg a - d ∈ y.cone) (h : X.InjOn .univ (f.pushMap u).hom) : Y.InjOn .univ u.hom :=
  Mod.injOn_of_deg u fun y _ d m hm z => by
    obtain ⟨a, b, hb, n⟩ := H y d
    obtain ⟨s, hs, e⟩ := (f.injOn_pushMap_iff u).1 h (f.pt y) a (b • m) (M.smul_mem' hb hm) (by rw [map_smul, z, smul_zero])
    exact y.killed_of_smul n ⟨_, mt (f.mem_pt s.mem).2 hs, e⟩

theorem injOn_push_of_le (l : X.irr.map f.ring ≤ Y.irr.radical) (h : Y.InjOn .univ u.hom) : X.InjOn .univ (f.pushMap u).hom :=
  (f.injOn_pushMap_iff u).2 fun x _ m _ z => by
    obtain ⟨s, hs, n⟩ := x.exists_form
    obtain ⟨j, e⟩ := Ideal.radical_le_radical_iff.2 (mem_torsion_iff_radical.1 (null_submodule.1 ((Mod.injOn_univ u).1 h) z)) (l (Ideal.mem_map_of_mem _ hs))
    exact ⟨s ^ j, mt (x.isPrime.mem_of_pow_mem j) n, by simpa using e⟩

namespace Cuts

theorem unit_surjective (c : f.Cuts I) (V : X.Mod) : Surjective (f.unit V).hom := fun x =>
  (f.toPull_surjective c.surj V (f.fromPush _ x)).imp fun _ h => f.fromPush_injective _ c.deg.1 ((f.fromPush_pushLift ..).trans h)

theorem ker_unit (c : f.Cuts I) (V : X.Mod) : (f.unit V).hom.ker = I • ⊤ := Submodule.ext fun m => by
  rw [← c.ker, ← f.ker_toPull c.surj, LinearMap.mem_ker, ← map_eq_zero_iff _ (f.fromPush_injective _ c.deg.1), f.fromPush_pushLift]; rfl

variable [X.Homog I]

def pushIso (c : f.Cuts I) : X.O.quot I ≅ f.push Y.O :=
  have e : I = (f.unit X.O).hom.ker := by rw [c.ker_unit]; simp
  Mod.isoOfBijective (Mod.desc (f.unit X.O) I e.le) ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ e),
    fun x => let ⟨a, h⟩ := c.unit_surjective X.O x; ⟨Submodule.Quotient.mk a, h⟩⟩ ≪≫ f.pushCongr f.pullStructureSheafIso

theorem tor_iff (c : f.Cuts I) (V : X.Mod) (i : ℕ) :
    Disjoint .univ (Y.supp (f.tor V (i + 1))) ↔ Disjoint .univ (X.supp ((X.O.quot I).tor V (i + 1))) := by
  rw [(Mod.Like.trans (U := .univ) (V.rightExact.like_tor (S := .univ) (.of_iso c.pushIso) _) (Mod.tor_comm ..)).disjoint_iff,
    ← zero_add i, Map.tor, Mod.tor, tor_iterate, tor_iterate, disjoint_first, disjoint_first]
  generalize syz^[i] V = V
  refine .trans ?_ (f.injOn_tensor_push _ _).symm
  refine .trans (.symm ?_) ⟨injOn_push_of_le c.irr_le, injOn_of_push fun y d => (c.deg.2 d).imp fun _ e => by simp [e]⟩
  exact injOn_congr (a := (TensorProduct.rid Y.A (f.Pull (syz V))).toLinearMap) (b := (TensorProduct.rid Y.A (f.Pull (cover V))).toLinearMap)
    (f' := f.pullLin (toCover V).hom) (.of_bijective (LinearEquiv.bijective _)) (.of_injective (LinearEquiv.injective _)) (ext' (by simp))

theorem finiteTor_of_perfect (c : f.Cuts I) (p : X.Perfect (X.A ⧸ I)) : f.FiniteTor := finiteTor_iff.2 <| p.bounded.imp fun _ h V _ =>
  (c.tor_iff V _).2 (disjoint_tor (V := X.O.quot I) h (Set.mapsTo_univ ..) (by omega))

theorem independent (c : g.Cuts I) (h : f.Acyclic .univ (X.O.quot I)) : f.Independent g := .of_lines <| c.deg.2.forall.2 fun a =>
  .of_iso (f.acyclic_of_equiv (V := (g.push X'.O).twist a) h (Mod.equiv c.pushIso).symm) (g.pushTwist X'.O a)

theorem acyclic (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) (h : X.RegularSeq V (l.map Form.val)) :
    f.Acyclic .univ V := fun i => (c.tor_iff V i).2 (r.acyclic_tensor h i)

theorem independent_of_regularSeq (c : g.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val))
    (r' : Y.RegularSeq Y.A (l.map fun s => f.ring s.val)) : f.Independent g := c.independent (r.acyclic_pull r')

theorem finiteTor [IsNoetherianRing X.A] (c : f.Cuts (.ofList (l.map Form.val))) (r : X.RegularSeq X.A (l.map Form.val)) : f.FiniteTor := c.finiteTor_of_perfect r.perfect

theorem finiteTor_divisor [IsNoetherianRing X.A] {s : X.Form} (c : f.Cuts (.span {s.val})) (r : X.RegularSeq X.A [s.val]) : f.FiniteTor :=
  finiteTor (l := [s]) (by simpa) r

end Cuts
end Map
end RamanujanBound.Variety
