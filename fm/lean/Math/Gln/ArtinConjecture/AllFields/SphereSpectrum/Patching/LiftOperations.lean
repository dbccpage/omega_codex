import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.ComplexOperations
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.Pat.Ops
open Ch FreeDiagramCells
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {J : Type} [SmallCategory J] {X Y Z : Cx p J} {a : Lift X} {b : Lift Y} {c : Lift Z}

theorem DegreeZeroChainMap₂.Sp.of_eq {f g : DegreeZeroChainMap₂ X Y} (h : f.Sp a b) (e : ∀ j x, f.f j x = g.f j x) : g.Sp a b := StableData.Sph.congr h e
theorem DegreeZeroChainMap₂.Sp.then {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ Y Z} (h : f.Sp a b) (k : g.Sp b c) : (f.comp g).Sp a c := StableData.Sph.post h k
theorem DegreeZeroChainMap₂.Sp.minus {f g : DegreeZeroChainMap₂ X Y} (h : f.Sp a b) (k : g.Sp a b) : (f.sub g).Sp a b := StableData.Sph.sub h k
theorem gammaSpaceModel_id (a : Lift X) : (DegreeZeroChainMap₂.id X).Sp a a := sph_id a
theorem gammaSpaceModel_zero : DegreeZeroChainMap₂.zero.Sp a b := sph_zero

theorem Basic.cone (H : Basic p J) {f : DegreeZeroChainMap₂ X Y} (h : f.Sp a b) : ∃ w, (inr f).Sp b w := by
  let ψ := (DegreeZeroChainMap₂.id X).pair f
  let r := snd.sub (fst.comp f)
  have s : IsShortExactComplexes₂ ψ r := ⟨fun _ _ _ e => congrArg Prod.fst e, fun j y =>
    ⟨fun e => ⟨y.1, Prod.ext rfl (sub_eq_zero.1 e).symm⟩, fun ⟨x, e⟩ => e ▸ sub_self (f.f j x)⟩,
    fun j y => ⟨(0, y), sub_eq_self.2 (f.f j).map_zero⟩⟩
  have z j x : r.f j (ψ.f j x) = 0 := sub_self (f.f j x)
  obtain ⟨v, hv⟩ := (Stable.cat J J J).exists_source b (coneDesc ψ r z).isMap (s.qis z)
  have key {T : Cx p J} {t} (g : DegreeZeroChainMap₂ T (both X Y)) (k : (g.comp r).Sp t b) : (g.comp (inr ψ)).Sp t v :=
    hv.cancel_target (s.qis z) (DegreeZeroChainMap₂.isMap _) k
  obtain ⟨w, hw⟩ := H.coker (f := ((DegreeZeroChainMap₂.id X).pair .zero).comp (inr ψ)) (g := coneMap ψ snd) ⟨fun _ _ _ e => congrArg (·.2.1) e,
    fun j y => ⟨fun e => ⟨y.2.1, congrArg (fun u => (u.1, y.2.1, u.2)) e.symm⟩, fun ⟨x, e⟩ => e ▸ rfl⟩, fun j y => ⟨(y.1, 0, y.2), rfl⟩⟩
    (key _ (gammaSpaceModel_zero.minus h))
  exact ⟨w, (key (DegreeZeroChainMap₂.zero.pair (.id Y)) ((gammaSpaceModel_id b).of_eq fun j _ => (sub_eq_self.2 (f.f j).map_zero).symm)).then hw⟩

theorem Basic.push (H : Basic p J) {f : DegreeZeroChainMap₂ X Y} {g : DegreeZeroChainMap₂ X Z} (hf : f.Sp a b) (hg : g.Sp a c) :
    ∃ (W : Cx p J) (w : Lift W) (f' g' h : _), IsPush X Y Z W (fun j => f.f j) (fun j => g.f j) f' g' h ∧ Sph (𝟭 J) b w 0 f' ∧
      Sph (𝟭 J) c w 0 g' := by
  obtain ⟨v, -, hv⟩ := H.pi (X := fun i : Bool => i.rec Y Z) (P := both Y Z) (π := fun | false => fst | true => snd)
    (fun | false => b | true => c) ⟨fun _ => DegreeZeroChainMap₂.isMap _, fun j n x m =>
      ⟨(x false, x true), ⟨mem_cast (m false), mem_cast (m true)⟩, fun | false | true => rfl⟩, fun _ _ _ _ h => Prod.ext (h false) (h true)⟩
  have pair {T : Cx p J} {t} {f : DegreeZeroChainMap₂ T Y} {g : DegreeZeroChainMap₂ T Z} (hf : f.Sp t b) (hg : g.Sp t c) : (f.pair g).Sp t v :=
    hv _ _ _ fun | false => hf | true => hg
  obtain ⟨w, hw⟩ := H.cone (pair hf (gammaSpaceModel_zero.minus hg))
  refine ⟨_, w, fun _ y => (0, y, 0), fun _ z => (0, 0, z), fun _ x => (x, 0),
    ⟨⟨fun _ _ _ => Prod.ext rfl (add_zero _).symm, fun _ _ _ m => ⟨mem_cast m, zero_mem _⟩,
      fun φ _ => Prod.ext rfl ((both Y Z).map φ).map_zero.symm⟩, fun j x => ?_, fun j w => ⟨w.1, w.2.1, w.2.2, by simp⟩, by simp⟩,
    (pair (gammaSpaceModel_id b) gammaSpaceModel_zero).then hw, (pair gammaSpaceModel_zero (gammaSpaceModel_id c)).then hw⟩
  rw [cone_d]; simp [DegreeZeroChainMap₂.pair, DegreeZeroChainMap₂.sub, DegreeZeroChainMap₂.zero]

theorem Basic.fibre (H : Basic p J) {g : DegreeZeroChainMap₂ X Y} (hg : g.Sp a b)
    (su : ∀ j n, ∀ y ∈ DifferentialGrading.X n, d y = 0 → ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ ∃ h, d h = g.f j x - y) :
    ∃ (F : Cx p J) (f : Lift F) (σ : DegreeZeroChainMap₂ F X), σ.Sp f a ∧ (∀ j u, d u = 0 → ∃ h, d h = g.f j (σ.f j u)) ∧ ∀ j n, 0 ≤ n →
      (∀ x ∈ DifferentialGrading.X n, d x = 0 → (∃ h, d h = g.f j x) → ∃ u, d u = 0 ∧ σ.f j u = x) ∧
      ∀ u ∈ DifferentialGrading.X n, d u = 0 → (∃ x, d x = σ.f j u) → ∃ v, d v = u := by
  obtain ⟨E, q, r, h, hn, hd, inj, ex⟩ : ∃ (E : Cx p J) (q : DegreeZeroChainMap₂ E X) (r : DegreeZeroChainMap₂ E Y) (h : ∀ j, E.M j →+ Y.M j),
      IsNat (𝟭 J) E Y 1 (fun j => h j) ∧ (∀ j e, h j (d e) = g.f j (q.f j e) - r.f j e - d (h j e)) ∧
      (∀ {j e e'}, q.f j e = q.f j e' ∧ r.f j e = r.f j e' ∧ h j e = h j e' → e = e') ∧ ∀ j n, 0 ≤ n → ∀ {x y z}, x ∈ DifferentialGrading.X n →
        y ∈ DifferentialGrading.X n → z ∈ DifferentialGrading.X (n + 1) → (n = 0 → g.f j x - y = d z) → ∃ e, q.f j e = x ∧ r.f j e = y ∧ h j e = z := by
    obtain ⟨E, q, h, hn, hd, inj, ex⟩ := exists_fib ((fst.comp g).sub snd)
    exact ⟨E, q.comp fst, q.comp snd, h, hn, hd, fun e => inj _ _ _ (Prod.ext e.1 e.2.1) e.2.2, fun j n l x y z a b c e =>
      (ex j n l (x, y) ⟨mem_cast a, mem_cast b⟩ z c e).imp fun _ e => ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, e.2⟩⟩
  have hm {j n e} (m : e ∈ DifferentialGrading.X n) : h j e ∈ DifferentialGrading.X (n + 1) := hn.deg j m
  have cyc {j e} (z : d e = 0) : d (h j e) = g.f j (q.f j e) - r.f j e := (sub_eq_zero.1 (by rw [← hd, z, map_zero])).symm
  obtain ⟨v, hv⟩ : ∃ v, q.Sp v a := (Stable.cat J J J).exists_source a q.isMap fun j => q.qis (j := j) fun n l => by
    refine ⟨fun e me x mx z k => ?_, fun x m z => ?_⟩
    · obtain ⟨w, hw⟩ := ex j _ (by omega) mx (sub_mem (g.mem mx) (hm me)) (zero_mem _) (by omega)
      exact ⟨w, inj (by simp [← q.comm, ← r.comm, g.comm, hd, hw, k, cyc z])⟩
    · obtain ⟨w, hw⟩ := ex j _ l m (g.mem m) (zero_mem _) (by simp)
      exact ⟨w, 0, inj (by simp [← q.comm, ← r.comm, g.comm, hd, hw, z]), by simp [hw]⟩
  have : ((q.comp g).sub r).Sp v b := Null.sph ⟨_, hn, fun j e => sub_eq_iff_eq_add'.1 (hd j e).symm⟩
  obtain ⟨F, i, s⟩ := exists_ker r fun j y => of_parts (Y.isDG j) (r.f j).range fun n => by
    have m := (Y.isDG j).part_mem n y
    obtain l | rfl | l := lt_trichotomy n 0
    · rw [of_neg m]; exact zero_mem _
    · obtain ⟨x, mx, -, k⟩ := su j _ _ m (of_neg (d_mem m rfl))
      obtain ⟨z, mz, k⟩ := (Y.isDG j).exists_homog (sub_mem (g.mem mx) m) k
      exact (ex j _ le_rfl mx m mz fun _ => k.symm).imp fun _ h => h.2.1
    · exact (ex j _ l.le (zero_mem _) m (zero_mem _) (by omega)).imp fun _ h => h.2.1
  obtain ⟨f, hf⟩ := H.ker s (((hv.then hg).minus this).of_eq fun _ _ => sub_sub_cancel _ _)
  have ri j u : r.f j (i.f j u) = 0 := (s.exact j _).2 ⟨u, rfl⟩
  have cy {j u} (z : d u = 0) : d (h j (i.f j u)) = g.f j (q.f j (i.f j u)) := by rw [cyc (by simp [i.comm, z]), ri, sub_zero]
  refine ⟨F, f, i.comp q, hf.then hv, fun j u z => ⟨_, cy z⟩, fun j n l => ⟨fun x m z k => ?_, fun u m z k => ?_⟩⟩
  · obtain ⟨y, my, k⟩ := (Y.isDG j).exists_homog (g.mem m) k
    obtain ⟨w, hw⟩ := ex j _ l m (zero_mem _) my (by simp [k])
    obtain ⟨w, rfl⟩ := (s.exact j w).1 hw.2.1
    exact ⟨w, s.inj j (inj (by simp [← i.comm, ← q.comm, ← r.comm, hd, hw, z, k])), hw.1⟩
  · obtain ⟨x, mx, k⟩ := (X.isDG j).exists_homog (q.mem (i.mem m)) k
    have mc := sub_mem (g.mem mx) (hm (i.mem m))
    obtain ⟨x', mx', z', k'⟩ := su j _ _ mc (by simp [g.comm, k, cy z])
    obtain ⟨y, my, k'⟩ := (Y.isDG j).exists_homog (sub_mem (g.mem mx') mc) k'
    obtain ⟨w, hw⟩ := ex j _ (by omega) (sub_mem mx mx') (zero_mem _) (neg_mem my) (by omega)
    obtain ⟨w, rfl⟩ := (s.exact j w).1 hw.2.1
    exact ⟨w, s.inj j (inj (by simp [← i.comm, ← q.comm, ← r.comm, hd, hw, z', k, k', ri]))⟩

section Sum
variable {S : Cx p J} {ι : ℕ → DegreeZeroChainMap₂ X S} {e : ∀ j, (ℕ →₀ X.M j) ≃ₗ[ZMod p] S.M j} (he : ∀ j k x, e j (.single k x) = (ι k).f j x)
include he

theorem sum_ind {j} {Q : S.M j → Prop} (of : ∀ k x, Q ((ι k).f j x)) (add : ∀ x y, Q x → Q y → Q (x + y)) : ∀ y, Q y :=
  (e j).surjective.forall.2 fun y => y.induction_linear (by simpa using of 0 0) (fun _ _ => by simpa using add _ _) (by simpa [he])

theorem sum_desc {n} (f : ℕ → ∀ j, X.M j → Y.M j) (m : ∀ k, IsNat (𝟭 J) X Y n (f k)) : ∃ g : ∀ j, S.M j →ₗ[ZMod p] Y.M j,
    IsNat (𝟭 J) S Y n (fun j => g j) ∧ (∀ k j x, g j ((ι k).f j x) = f k j x) ∧
      ((∀ k j x, d (f k j x) = f k j (d x)) → ∀ j y, d (g j y) = g j (d y)) := by
  obtain ⟨g, hg⟩ : ∃ g : ∀ j, S.M j →ₗ[ZMod p] Y.M j, ∀ k j x, g j ((ι k).f j x) = f k j x := by
    let F j k : X.M j →ₗ[ZMod p] Y.M j := (m k).lm j
    exact ⟨fun j => Finsupp.lsum ℕ (F j) ∘ₗ (e j).symm.toLinearMap, fun k j x => by simp [← he]; rfl⟩
  have h₁ j l : ∀ y, g j ((S.isDG j).part l y) ∈ DifferentialGrading.X (l + n) := sum_ind he (fun k x => by
    rw [← DegreeZeroChainMap₂.part, hg]; exact (m k).deg j (IsDifferentialGraded.part_mem _ _ _)) fun _ _ a b => by simpa using add_mem a b
  have h₂ i j (φ : i ⟶ j) : ∀ y, g j (S.map φ y) = Y.map φ (g i y) := sum_ind he (fun k x => by
    rw [← DegreeZeroChainMap₂.nat, hg, hg]; exact (m k).nat φ x) (by simp +contextual)
  exact ⟨g, ⟨fun j => (g j).map_add, fun j l y m => (S.isDG j).part_self m ▸ h₁ j l y, h₂ _ _⟩, hg,
    fun h j => sum_ind he (by simp [DegreeZeroChainMap₂.comm, hg, h]) (by simp +contextual)⟩

theorem sum_lift (fr : X.Free) (a : Lift X) : ∃ s, (∀ k, (ι k).Sp a s) ∧
    ∀ z : DegreeZeroChainMap₂ X X, z.Sp a a → ∃ w : DegreeZeroChainMap₂ S S, w.Sp s s ∧ ∀ k j x, w.f j ((ι k).f j x) = (ι (k + 1)).f j (z.f j x) := by
  obtain ⟨B, o, x, h⟩ := fr
  let u := CategoryTheory.Prod.fst J (Discrete ℕ)
  have bas {A C M : Type} [AddCommGroup M] [Module (ZMod p) M] (β : Module.Basis A (ZMod p) M) (v : C → M) (r : A → C) (hr : Bijective r)
      (h : ∀ a, β a = v (r a)) : Bijective (Finsupp.linearCombination (ZMod p) v) := by
    rw [show v = β.reindex (.ofBijective r hr) from funext (hr.2.forall.2 (by simp [h])), ← Module.Basis.coe_repr_symm]
    exact LinearEquiv.bijective _
  let β j : Module.Basis _ _ _ := ⟨(LinearEquiv.ofBijective _ (h.basis j)).symm⟩
  have hβ j s : β j s = X.map s.2 (x s.1) := by simp [β]
  have h₁ : (X.comap u).IsBasis (fun b : B × Discrete ℕ => (o b.1, b.2)) fun b => x b.1 := ⟨fun _ => h.deg _, fun j =>
    bas (β j.1) _ (fun s => ⟨(s.1, j.2), s.2, 𝟙 _⟩) (bijective_iff_has_inverse.2 ⟨fun s => ⟨s.1.1, s.2.1⟩, fun _ => rfl, by
      rintro ⟨⟨b, k⟩, φ, ψ⟩
      obtain rfl : k = j.2 := Discrete.ext (Discrete.eq_of_hom ψ)
      rfl⟩) (hβ _)⟩
  have h₂ : S.IsBasis (fun b : B × Discrete ℕ => o b.1) fun b => (ι b.2.as).f _ (x b.1) := ⟨fun _ => (h.deg _).imp fun _ => DegreeZeroChainMap₂.mem _, fun j =>
    bas ((Finsupp.basis fun _ => β j).map (e j)) _ (fun s => ⟨(s.2.1, ⟨s.1⟩), s.2.2⟩)
      (bijective_iff_has_inverse.2 ⟨fun s => ⟨s.1.2.as, s.1.1, s.2⟩, fun _ => rfl, fun _ => rfl⟩) (by simp [he, hβ, DegreeZeroChainMap₂.nat])⟩
  obtain ⟨s, hs⟩ := (Stable.kan _ J).exists_kan (u := u) (Y := S) (f := fun j => (ι j.2.as).f j.1) (a.comap u)
    ⟨⟨fun j => ((ι _).f j.1).map_add, fun j => (ι _).isMap.deg j.1, fun φ x => by rw [Discrete.eq_of_hom φ.2]; exact DegreeZeroChainMap₂.nat _ _ _ _ _⟩,
      fun j => (ι j.2.as).comm j.1⟩ h₁ h₂
  have up {I : Type} [SmallCategory I] (v : I ⥤ J × Discrete ℕ) {T : Cx p I} {t : Lift T} {f} (k : Sph (v ⋙ u) t a 0 f) :
      Sph v t (a.comap u) 0 f :=
    (a.sph_comap u).cancel_target (fun _ => quasiIso_id) ⟨⟨k.isMap.add, k.isMap.deg, k.isMap.nat⟩, k.isMap.comm⟩ k
  refine ⟨s, fun k => (up (Prod.sectL J ⟨k⟩) (sph_id a)).comp hs, fun z hz => ?_⟩
  obtain ⟨g, hn, hg, hd⟩ := sum_desc he _ fun k => (z.comp (ι (k + 1))).isMap.1
  obtain ⟨w, hw⟩ := exists_degreeZeroChainMap ⟨hn, hd fun _ => DegreeZeroChainMap₂.comm _⟩
  have e k j x : w.f j ((ι k).f j x) = (ι (k + 1)).f j (z.f j x) := (congrFun₂ hw j _).symm.trans (hg k j x)
  have ds {n f} (m : IsNat (𝟭 _) (X.comap u) (S.comap u) n f) := sum_desc he (Y := S) (n := n) (fun k j => f (j, ⟨k⟩)) fun k =>
    ⟨fun j => m.add (j, _), fun j => m.deg (j, _), fun {i j} φ => m.nat (i := (i, ⟨k⟩)) (j := (j, ⟨k⟩)) (φ, 𝟙 _)⟩
  refine ⟨w, (Stable.kan _ J).rigid ⟨_, _, _, h₂⟩ ⟨_, _, _, h₁⟩ hs (s.sph_comap u) (sph_id _) (fun n _ f m => ?_)
    (fun n _ (f : ∀ j, S.M j → S.M j) m ⟨l, hl, k⟩ => ?_) w.isMap (sph_comap_iff.2 ?_), e⟩
  · obtain ⟨g, hn, hg, hd⟩ := ds m.1
    exact ⟨_, ⟨hn, hd fun _ j => m.comm (j, _)⟩, Null.zero.congr fun j x => (sub_eq_zero.2 (hg j.2.as j.1 x).symm).symm⟩
  · obtain ⟨g, hn, hg, -⟩ := ds hl
    have this j : ∀ y, f j y = d (g j y) + g j (d y) := sum_ind he (fun i x => by rw [DegreeZeroChainMap₂.comm, hg, hg]; exact k (j, ⟨i⟩) x)
      fun x y a b => by rw [show f j (x + y) = f j x + f j y from m.add j x y, a, b]; simp only [map_add]; abel
    exact ⟨_, hn, this⟩
  · exact ((up ((𝟭 J).prod (Discrete.functor fun k : ℕ => ⟨k + 1⟩)) ((a.sph_comap u).post hz)).comp hs).congr fun j x => (e j.2.as j.1 x).symm
end Sum

theorem Basic.tel (H : Basic p J) (fr : X.Free) {z : DegreeZeroChainMap₂ X X} (hz : z.Sp a a) :
    ∃ (T : Cx p J) (t : Lift T) (π : ℕ → DegreeZeroChainMap₂ X T), IsTelescope X T (fun j => z.f j) (fun k j => (π k).f j) ∧ ∀ k, (π k).Sp a t := by
  obtain ⟨S, ι, e, he⟩ := exists_sum X
  obtain ⟨s, hι, hs⟩ := sum_lift he fr a
  obtain ⟨w, hw, ew⟩ := hs z hz
  have es j k x : (e j).symm ((ι k).f j x) = .single k x := by simp [← he]
  have hD j y : ((DegreeZeroChainMap₂.id S).sub w).f j y = y - w.f j y := rfl
  obtain ⟨T, q, ses⟩ := exists_coker ((DegreeZeroChainMap₂.id S).sub w) fun j => (injective_iff_map_eq_zero _).2 fun y h => by
    have : ∀ y, (e j).symm (w.f j y) 0 = 0 ∧ ∀ i, (e j).symm (w.f j y) (i + 1) = z.f j ((e j).symm y i) :=
      sum_ind he (by simp [ew, es, Finsupp.single_apply, apply_ite (z.f j)]) (by simp +contextual)
    specialize this y
    rw [hD, sub_eq_zero] at h; rw [← h] at this
    exact (e j).symm.map_eq_zero_iff.1 (Finsupp.ext fun i => i.rec this.1 fun i ih => by simp [this.2, ih])
  obtain ⟨t, ht⟩ := H.coker ses ((gammaSpaceModel_id s).minus hw)
  have step k j x : q.f j ((ι (k + 1)).f j (z.f j x)) = q.f j ((ι k).f j x) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← ew]; exact (ses.exact j _).2 ⟨_, hD j _⟩
  refine ⟨T, t, fun k => (ι k).comp q, ⟨fun _ => DegreeZeroChainMap₂.isMap _, step, fun j => (ses.surj j).forall.2 fun y => ?_, fun k j x h => ?_⟩,
    fun k => (hι k).then ht⟩
  · have : ∀ y, ∀ᶠ k in Filter.atTop, ∃ x, q.f j ((ι k).f j x) = q.f j y := sum_ind he
      (fun k x => Filter.eventually_atTop.2 ⟨k, Nat.le_induction ⟨x, rfl⟩ fun _ _ ⟨x, h⟩ => ⟨_, (step _ _ _).trans h⟩⟩)
      fun _ _ a b => (a.and b).mono fun _ ⟨⟨x, a⟩, y, b⟩ => ⟨x + y, by simp [a, b]⟩
    exact (this y).exists
  obtain ⟨v, hv⟩ : ∃ v : ℕ → (ℕ →₀ X.M j) →+ X.M j, ∀ N k x, v N (.single k x) = (z.f j)^[N - k] x :=
    ⟨fun N => Finsupp.liftAddHom fun k => .mk' _ (iterate_map_add (z.f j) (N - k)), by simp⟩
  have : ∀ y, ∀ᶠ N in Filter.atTop, v N ((e j).symm (w.f j y)) = v N ((e j).symm y) := sum_ind he
    (fun k x => (Filter.eventually_gt_atTop k).mono fun N h => by simp [ew, es, hv, show N - k = N - (k + 1) + 1 by omega])
    fun _ _ a b => (a.and b).mono (by simp +contextual)
  obtain ⟨y, hy⟩ := (ses.exact j ((ι k).f j x)).1 h
  obtain ⟨N, hN⟩ := (this y).exists
  exact ⟨N - k, by rw [← hv, ← es, ← hy, hD]; simp [hN]⟩

theorem fitting_tower {M : Type} [AddCommGroup M] (z : M →+ M) (V N : AddSubgroup M) (hV : Set.MapsTo z V V) (hN : Set.MapsTo z N N) (k : ℕ)
    (su : ∀ x ∈ V, ∃ y ∈ V, z^[k] x - z^[k + 1] y ∈ N) (inj : ∀ x ∈ V, z^[k + 1] x ∈ N → z^[k] x ∈ N) :
    (∀ c : ℕ → M, (∀ i, c i ∈ V) → ∃ b : ℕ → M, (∀ i, b i ∈ V) ∧ ∀ i, b i - z (b (i + 1)) - c i ∈ N) ∧
    (∀ x ∈ V, ∃ b : ℕ → M, b 0 = z^[k] x ∧ (∀ i, b i ∈ V) ∧ ∀ i, b i - z (b (i + 1)) ∈ N) ∧
    ∀ b : ℕ → M, (∀ i, b i ∈ V) → (∀ i, b i - z (b (i + 1)) ∈ N) → (∃ m, z^[m] (b 0) ∈ N) → ∀ i, b i ∈ N := by
  have down {P : ℕ → Prop} (h : P k) (s : ∀ m, P (m + 1) → P m) : P 0 := Nat.decreasingInduction' (fun m _ _ => s m) k.zero_le h
  choose! w wV hw using su
  have key x (hx : x ∈ V) (c : ℕ → M) (hc : ∀ i, c i ∈ V) :
      ∃ b : ℕ → M, b 0 = z^[k] x ∧ (∀ i, b i ∈ V) ∧ ∀ i, b i - z (b (i + 1)) - z^[k] (c i) ∈ N := by
    let a (i : ℕ) : M := i.rec x fun i a => w (a - c i)
    have m (i : ℕ) : a i ∈ V := i.rec hx fun i h => wV _ (sub_mem h (hc i))
    refine ⟨fun i => z^[k] (a i), rfl, fun i => hV.iterate k (m i), fun i => ?_⟩
    have := hw _ (sub_mem (m i) (hc i))
    rwa [iterate_map_sub, iterate_succ_apply', sub_right_comm] at this
  refine ⟨down (P := fun m => ∀ c : ℕ → M, (∀ i, c i ∈ V) → ∃ b : ℕ → M, (∀ i, b i ∈ V) ∧ ∀ i, b i - z (b (i + 1)) - z^[m] (c i) ∈ N)
    (fun c h => (key 0 V.zero_mem c h).imp fun _ h => h.2) fun m ih c h => ?_, fun x h => by simpa using key x h 0 (by simp), fun b m h z0 => ?_⟩
  · obtain ⟨b, hb, e⟩ := ih (fun i => c (i + 1)) fun _ => h _
    refine ⟨fun i => b i + z^[m] (c i), fun i => V.add_mem (hb i) (hV.iterate m (h i)), fun i => ?_⟩
    convert e i using 1
    simp only [iterate_succ_apply', map_add]; abel
  have st m i : z^[m] (b i) ∈ N ↔ z^[m + 1] (b (i + 1)) ∈ N := by
    rw [← N.add_mem_cancel_left (y := z^[m + 1] _) (hN.iterate m (h i))]; simp
  refine down (P := fun m => ∀ i, z^[m] (b i) ∈ N) (fun i => ?_) fun m h i => (st m i).2 (h _)
  obtain ⟨l, hl⟩ : ∃ l, z^[l] (b i) ∈ N := i.rec z0 fun i ⟨l, h⟩ => ⟨_, (st l i).1 h⟩
  replace hl : z^[k] (z^[l] (b i)) ∈ N := hN.iterate k hl
  induction l with
  | zero => exact hl
  | succ l ih => exact ih (inj _ (hV.iterate l (m i)) (by rwa [iterate_succ_apply'] at hl))

theorem Basic.split (H : Basic p J) {z : DegreeZeroChainMap₂ X X} (hz : z.Sp a a) (fit : ∀ j, Fitting (z.f j)) {T : Cx p J} {π : ℕ → DegreeZeroChainMap₂ X T}
    (tel : IsTelescope X T (fun j => z.f j) fun k j => (π k).f j) :
    ∃ (F : Cx p J) (f : Lift F) (σ : DegreeZeroChainMap₂ F X), σ.Sp f a ∧ ∀ j, IsQuasiIsomorphism ((σ.comp (π 0)).f j) := by
  choose k hk using fit
  have tw j n := fitting_tower (z.f j) (DifferentialGrading.X n ⊓ d.ker) d.range (fun x m => ⟨z.mem m.1, by simp [z.comm, show d x = 0 from m.2]⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, z.comm j x⟩) (k j n) (fun x m =>
      let ⟨y, a, b, w, e⟩ := (hk j n x m.1 m.2).1; ⟨y, ⟨a, b⟩, w, eq_sub_of_add_eq' e.symm⟩) fun x m => (hk j n x m.1 m.2).2
  obtain ⟨P, r, pi⟩ := exists_pi fun _ : ℕ => X
  obtain ⟨b, hr, hb⟩ := H.pi (fun _ => a) pi
  obtain ⟨g, hg⟩ := pi_lift pi fun i => (r i).sub ((r (i + 1)).comp z)
  replace hg i j y : (r i).f j (g.f j y) = (r i).f j y - z.f j ((r (i + 1)).f j y) := hg i j y
  have cyc {j n} (x : ℕ → X.M j) (m : ∀ i, x i ∈ DifferentialGrading.X n ⊓ d.ker) : ∃ y ∈ DifferentialGrading.X n, d y = 0 ∧ ∀ i, (r i).f j y = x i :=
    (pi.surj j n x fun i => (m i).1).imp fun y h => ⟨h.1, pi_ext pi fun i => by simpa [← DegreeZeroChainMap₂.comm, h.2] using (m i).2, h.2⟩
  have bd {j n y} (m : y ∈ DifferentialGrading.X n) (h : ∀ i, (r i).f j y ∈ d.range) : ∃ w, d w = y := by
    choose x mx e using fun i => (X.isDG j).exists_homog ((r i).mem m) (h i)
    exact (pi.surj j _ x mx).imp fun w h => pi_ext pi fun i => by rw [← DegreeZeroChainMap₂.comm, h.2, e]
  obtain ⟨F, f, σ, hσ, h₁, h₂⟩ := H.fibre (hb _ b g fun i => ((hr i).minus ((hr (i + 1)).then hz)).of_eq fun j y => (hg i j y).symm)
    fun j n y m c => by
      obtain ⟨x, mx, e⟩ := (tw j n).1 (fun i => (r i).f j y) fun i => ⟨(r i).mem m, by simp [DegreeZeroChainMap₂.comm, c]⟩
      exact (cyc x mx).imp fun w h => ⟨h.1, h.2.1, bd (sub_mem (g.mem h.1) m) (by simpa only [map_sub, hg, h.2.2] using e)⟩
  refine ⟨F, f, σ.comp (r 0), hσ.then (hr 0), fun j => DegreeZeroChainMap₂.qis _ fun n l => ?_⟩
  have it i m x : (π (i + m)).f j ((z.f j)^[m] x) = (π i).f j x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ← ih]; exact tel.step _ _ _
  have dz m x : d ((z.f j)^[m] x) = (z.f j)^[m] (d x) := Function.Commute.iterate_right (z.comm j) m x
  refine ⟨fun u m y _ c (e : d y = (π 0).f j ((r 0).f j (σ.f j u))) => (h₂ j n l).2 u m c (bd (σ.mem m) ?_), fun y m c => ?_⟩
  · obtain ⟨w, hw⟩ := h₁ j u c
    refine (tw j n).2.2 (fun i => (r i).f j (σ.f j u)) (fun i => ⟨(r i).mem (σ.mem m), by simp [DegreeZeroChainMap₂.comm, c]⟩)
      (fun i => ⟨(r i).f j w, by rw [DegreeZeroChainMap₂.comm, hw, hg]⟩) ?_
    obtain ⟨i, x, rfl⟩ := tel.surj j y
    rw [← it 0 i, zero_add, DegreeZeroChainMap₂.comm, ← sub_eq_zero, ← map_sub] at e
    obtain ⟨m, e⟩ := tel.ker _ _ _ e
    rw [iterate_map_sub, sub_eq_zero, ← dz, ← iterate_add_apply] at e
    exact ⟨_, _, e⟩
  obtain ⟨i, x, mx, cx, w, e⟩ : ∃ i, ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ ∃ w, (π i).f j ((z.f j)^[k j n] x) = y + d w := by
    obtain ⟨i, x, e⟩ := tel.surj j y
    replace e : (π i).f j ((X.isDG j).part n x) = y := by rw [DegreeZeroChainMap₂.part, e, IsDifferentialGraded.part_self _ m]
    rw [← e, DegreeZeroChainMap₂.comm] at c
    obtain ⟨m, c⟩ := tel.ker _ _ _ c
    exact ⟨i + m + k j n, _, Set.MapsTo.iterate (f := z.f j) (s := {x | x ∈ DifferentialGrading.X n}) (fun _ => z.mem) m ((X.isDG j).part_mem n x),
      (dz _ _).trans c, 0, by simp [it, e]⟩
  induction i generalizing x w with
  | succ i ih =>
    obtain ⟨x', a, b, v, h⟩ := (hk j n x mx cx).1
    rw [h, map_add, iterate_succ_apply', tel.step, ← DegreeZeroChainMap₂.comm] at e
    exact ih x' a b (w - (π (i + 1)).f j v) (by rw [map_sub, ← add_sub_assoc, ← e, add_sub_cancel_right])
  | zero =>
    obtain ⟨x, h0, mx, h⟩ := (tw j n).2.1 x ⟨mx, cx⟩
    obtain ⟨v, mv, cv, ev⟩ := cyc x mx
    obtain ⟨u, cu, rfl⟩ := (h₂ j n l).1 v mv cv (bd (g.mem mv) (by simpa only [hg, ev] using h))
    exact ⟨u, w, cu, by rw [← e, ← h0, ← ev]; rfl⟩

theorem stableOps (H : ∀ (J : Type) [SmallCategory J], Basic p J) : StableOps p where
  pi {ι J _ X P π} a h := by
    choose r hr using fun i => exists_degreeZeroChainMap (h.isMap i)
    obtain rfl : π = _ := funext hr
    refine ((H J).pi a h).imp fun b k => ⟨k.1, fun T t f m => ?_⟩
    obtain ⟨f, rfl⟩ := exists_degreeZeroChainMap m
    exact k.2 T t f
  push {J _ X Y Z a b c f g} _ hf hg := by
    obtain ⟨f, rfl⟩ := exists_degreeZeroChainMap hf.isMap
    obtain ⟨g, rfl⟩ := exists_degreeZeroChainMap hg.isMap
    exact (H J).push hf hg
  split {J _ X a z} fr hz fit := by
    obtain ⟨z, rfl⟩ := exists_degreeZeroChainMap hz.isMap
    obtain ⟨T, t, π, tel, hπ⟩ := (H J).tel fr hz
    obtain ⟨F, f, σ, hσ, q⟩ := (H J).split hz fit tel
    exact ⟨T, F, t, f, _, _, tel, hπ 0, hσ, q⟩

end ArtinAllFields.SphereSpectrum.Pat.Ops
