import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Cech
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.PontryaginThom
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.NormalCovering
import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {Γ P Q V J Y : Type} [Group Γ] [Group P] [Group Q]

section
variable {I K A : Type} [SmallCategory I] [SmallCategory K] [AddCommGroup A] [Module (ZMod p) A] [Mean p A]

@[simps toAct toMeanDiagram sub null] def thick (T : Act I J) (F : Fam p V fun _ : I => A) : Fam p (J × V) fun _ : I => A :=
  ⟨T.prod F.toAct, F.toMeanDiagram, fun i s => F.sub i (s.map Prod.snd), fun i s => F.null i (s.map Prod.snd),
    fun i _ _ n l => F.sub_anti i (by simpa) (List.map_subset _ l), fun i _ _ n l => F.null_anti i (by simpa) (List.map_subset _ l),
    fun φ s n => by simpa [comp_def] using F.sub_act φ (s.map Prod.snd) (by simpa), fun φ s n => by simpa [comp_def] using F.null_act φ (s.map Prod.snd) (by simpa),
    fun i s n => F.pair i _ (by simpa)⟩

theorem descend {F : Fam p V fun _ : I => A} {ι : ∀ i : I, Γ →* CategoryTheory.End i} {u : I ⥤ K} (q : IsQuot u ι) (inj : Function.Injective u.obj)
    {Φ : Sys (ZMod p) Γ V A} (cv : ∀ i, F.Covers i (ι i) Φ) {E X W U : Cx p K} {Z} (β : E.Tens X W) (β' : (E.comap u).Tens F.cx Z) (e : ∀ i, Φ.Ch ≃+ X.M (u.obj i))
    {a : Lift F.cx} {x : Lift X} {b : Lift E} {v : Lift U} {f} (sf : Sph u a x 0 f) (hf : ∀ i s, s ≠ [] → ∀ a ∈ F.sub i s, f i (F.of i s a) = e i (Φ.of s a))
    {n c} (sc : Sph u (tens β' (b.comap u) a) v n c) :
    ∃ k : ∀ j, W.M j → U.M j, Sph (𝟭 K) (tens β b x) v n k ∧ ∀ i y z, k _ (β.mul _ y (f i z)) = c i (β'.mul i y z) := by
  obtain ⟨g, sg, hg⟩ := β'.exists_sph β (b.sph_comap u) sf
  have mg := sg.isMap
  have kan := (F.isKan_orbits q cv e sf.isMap hf).tensor q.isCofib β'.swap β.swap mg fun i =>
    (F.cx.isDG i).induct (fun m z hz => (E.isDG _).induct (fun n y hy => by
      rw [β'.swap_mul hy hz, β.swap_mul hy (sf.isMap.deg i hz), add_zero, zmod_units_smul p, zmod_units_smul p, mg.map_smul, hg])
      (by simp +contextual [mg.add])) (by simp +contextual [mg.add, sf.isMap.add])
  have su (i) : Surjective (f i) := (e i).surjective.forall.2 <| Sys.Ch.ind' ⟨0, by simp [sf.isMap.map_zero]⟩
    (fun s n a m => ⟨_, hf i s n a (((cv i).sub ..).2 m)⟩) fun _ _ ⟨a, e⟩ ⟨b, f⟩ => ⟨a + b, by simp [sf.isMap.add, e, f]⟩
  have ex (i) : ∃ k : W.M (u.obj i) → U.M (u.obj i), ∀ z, k (g i z) = c i z := by
    obtain ⟨μ, hμ⟩ : ∃ μ : F.FamilyChains i →ₗ[ZMod p] E.M (u.obj i) →ₗ[ZMod p] U.M (u.obj i), ∀ z y, μ z y = c i (β'.mul i y z) :=
      ⟨((β'.mul i).compr₂ (sc.isMap.lm i)).flip, fun _ _ => rfl⟩
    have inv (γ z) : μ (F.push (ι i γ) z) = μ z := LinearMap.ext fun y => by
      have := sc.isMap.nat (ι i γ) (β'.mul i y z)
      simpa only [hμ, β'.nat, q.triv, Cx.map_id] using this
    have co : Φ.IsCo fun s a => μ (F.of i s a) :=
      { nil := by simp
        lin s := linOn_of_add fun a m b n => by rw [Fam.of_add (((cv i).sub ..).2 m) (((cv i).sub ..).2 n), map_add]
        null s a _ z := by rw [Fam.of_null (((cv i).null ..).2 z), map_zero]
        inv γ s a m _ := by rw [← inv γ (F.of i s a), Fam.push_of _ (((cv i).sub ..).2 m), (cv i).map, funext ((cv i).act γ)] }
    obtain ⟨ν, hν⟩ : ∃ ν : X.M (u.obj i) →+ _, ∀ z, ν (f i z) = μ z := by
      use (Φ.desc fun s a => μ (F.of i s a)).toAddMonoidHom.comp (e i).symm.toAddMonoidHom
      refine Fam.ext (F := F) (j := i) _ _ ?_ ?_ fun s n a m => ?_
      exacts [by simp [sf.isMap.add], by simp, by simp [hf i s n a m, co.desc_of (((cv i).sub ..).1 m)]]
    exact ⟨(β.isTensorProduct _).lift (ν.toZModLinearMap p).flip, β'.ext' _ _ (by simp [mg.add]) (sc.isMap.add i) (by simp [hg, IsTensorProduct.lift_eq, hν, hμ])⟩
  choose k hk using ex
  obtain ⟨k, rfl⟩ : ∃ l : ∀ j, W.M j → U.M j, (fun i => l (u.obj i)) = k :=
    (Equiv.piCongrLeft (fun j => W.M j → U.M j) (.ofBijective _ ⟨inj, q.obj⟩)).symm.surjective k
  have s := sc.congr fun i z => (hk i z).symm
  refine ⟨k, kan.sph (v := 𝟭 K) sg (mg.of_surjective (v := 𝟭 K) q.obj q.full (fun i => β.ind (fun _ _ y _ z _ => ?_) ?_) s.isMap) s, fun i y z => by rw [← hg, ← hk]⟩
  · obtain ⟨z, rfl⟩ := su i z; exact ⟨_, hg ..⟩
  · exact fun _ _ ⟨a, e⟩ ⟨b, f⟩ => ⟨a + b, by rw [mg.add, e, f]⟩
end

variable {ι : Γ →* P} {q : P →* Q}

theorem ker_iff (h : IsGrpExt ι q) (g) : q g = 1 ↔ ∃ γ, ι γ = g := (SetLike.ext_iff.1 h.ex g).symm

theorem exists_square (h : IsGrpExt ι q) : ∃ (H : Type) (_ : Group H) (l r : H →* P) (j : Γ →* H), (∀ g, q (l g) = q (r g)) ∧ (∀ γ, l (j γ) = ι γ) ∧
    (∀ γ, r (j γ) = 1) ∧ Surjective r ∧ ∀ g g', l g = l g' → r g = r g' → g = g' :=
  ⟨(q.comp (.fst P P)).eqLocus (q.comp (.snd P P)), inferInstance, (MonoidHom.fst ..).comp (Subgroup.subtype _), (MonoidHom.snd ..).comp (Subgroup.subtype _),
    (ι.prod 1).codRestrict _ fun γ => ((ker_iff h _).2 ⟨γ, rfl⟩).trans q.map_one.symm, (·.2), fun _ => rfl, fun _ => rfl, fun g => ⟨⟨(g, g), rfl⟩, rfl⟩,
    fun _ _ a b => Subtype.ext (Prod.ext a b)⟩

variable [MulAction P J] [MulAction P Y] [TopologicalSpace Y]

abbrev arr (g : P) : SingleObj.star P ⟶ SingleObj.star P := g

structure IsCover (F : Fam p V fun _ : SingleObj P => Y → ZMod p) (𝔉 : Fib Γ V) (ι : Γ →* P) (S : Submodule (ZMod p) (Y → ZMod p)) : Prop where
  act : ∀ γ, F.act (arr (ι γ)) = 𝔉.act γ
  map : ∀ g a y, F.map (arr g) a y = a (g⁻¹ • y)
  sub : ∀ i s a, a ∈ F.sub i s ↔ a ∈ S
  null : ∀ i s a, a ∈ F.null i s ↔ 𝔉.bd s ∨ a = 0

variable [ContinuousConstSMul P Y] {F : Fam p V fun _ : SingleObj P => Y → ZMod p} {𝔉 : Fib Γ V} {S : Submodule (ZMod p) (Y → ZMod p)}
  (h : IsCover F 𝔉 ι S) (ex : IsGrpExt ι q) (lc : ∀ a ∈ S, IsLocallyConstant a) (C : Cover P J Y)
  {K : List (J × V) → Prop} {b : IsSub ((Act.smul P J).prod F.toAct) fun _ => K} {L : Pic p P} {D : ℕ} {κ : List (J × V) → ZMod p} (sκ : IsSph b L D κ)
  (null : ∀ s, 𝔉.bd (s.map Prod.snd) → K s)
  (fin : ∀ j (s : List (J × V)), ∀ a ∈ S, {γ | ¬ K (s.map (Prod.map (ι γ • ·) id)) ∧ ∃ y ∈ C.Z j, a (ι γ • y) ≠ 0}.Finite)
include h ex lc sκ null fin

theorem IsCover.spherical {H : Type} [Group H] (l r : H →* P) (e : ∀ g, q (l g) = q (r g)) :
    ∃ c, (thick ((Act.smul P J).comap (SimplexObject.to J r r)) (F.comap (SimplexObject.to J r l))).Spherical ((C.dg p).comap (SimplexObject.down J r)) (OrientedSphereDiagram.comap (SimplexObject.to J r l) L) D c ∧
      ∀ x y, C.MemAllCells x.l y → ∀ s, s.length = D + 1 → ∀ a ∈ S, (c x s a).1 y = ∑ᶠ γ, κ (s.map (Prod.map (ι γ • ·) id)) * a (ι γ • y) := by
  choose m hm using fun g γ => (ker_iff ex (l g * ι γ * (r g)⁻¹)).1 (by simp [e, (ker_iff ex _).2 ⟨γ, rfl⟩])
  let B : Act (SimplexObject J r) Γ := ⟨fun φ => m φ.g, fun _ _ => ex.inj (by simp [hm]), fun _ _ _ => ex.inj (by simp [hm, mul_assoc])⟩
  obtain ⟨f, hf⟩ : ∃ f : ∀ x : SimplexObject J r, (Y → ZMod p) → Γ → C.sec p x.l, ∀ {x y}, C.MemAllCells x.l y → ∀ {a}, a ∈ S → ∀ γ, (f x a γ).1 y = a (ι γ • y) :=
    ⟨fun x a γ => if m : a ∈ S then C.cut _ _ ((lc a m).comp_continuous (continuous_const_smul (ι γ))) else 0, fun o a m γ => by simp [m, o.cut]⟩
  have fi (x : SimplexObject J r) (s : List (J × V)) {a} (m : a ∈ S) : {γ | ¬ K (s.map (Prod.map (ι γ • ·) id)) ∧ f x a γ ≠ 0}.Finite := by
    obtain ⟨j, k⟩ := List.exists_mem_of_ne_nil _ x.ne
    refine (fin j s a m).subset fun γ => .imp_right fun n => ?_
    contrapose! n; exact C.ext fun y o => (hf o m γ).trans (n y (o j k))
  set G := thick ((Act.smul P J).comap (SimplexObject.to J r r)) (F.comap (SimplexObject.to J r l))
  have sub {i s a} : a ∈ G.sub i s ↔ a ∈ S := h.sub ..
  obtain ⟨b', s⟩ := sκ.pull (G.toAct.prod B) (SimplexObject.to J r l) (fun v => Prod.map (ι v.2 • ·) id v.1) fun φ v =>
    Prod.ext (show ι (m φ.g v.2) • r φ.g • v.1.1 = l φ.g • ι v.2 • v.1.1 by simp [hm, mul_smul]) rfl
  refine ⟨_, s.collapse ((C.dg p).comap (SimplexObject.down J r)) (fun φ => bijective_iff_has_inverse.2 ⟨m φ.g⁻¹, fun _ => ex.inj ?_, fun _ => ex.inj ?_⟩) f
    (fun x s a m => by simpa [comp_def] using fi x s (sub.1 m)) (fun x s a z => ((h.null ..).1 z).symm.imp_right fun z γ => null _ (by simpa [comp_def] using z))
    (fun x s a m a' m' γ => C.ext fun y o => ?_) (fun φ s n a m γ => C.ext fun y o => ?_) (fun x s n v m γ => C.ext fun y o => ?_), fun x y o s n a m => ?_⟩
  iterate 2 simp [B, hm, mul_assoc]
  · simp [hf o, sub.1 m, sub.1 m', sub.1 (add_mem m m')]
  · refine (hf o (sub.1 (G.sub_act φ s n a m)) _).trans ((h.map (l φ.g) ..).trans (.trans ?_ ((o.map ((SimplexObject.down J r).map φ) _).trans (hf (o.hom φ) (sub.1 m) γ)).symm))
    simp [B, hm, mul_smul]
  · simp [hf o, sub.1 (m _), sub.1 ((G.pair x s n).1.1 v m)]
  · simp only [List.map_map, comp_def]
    refine (map_finsum (LinearMap.proj y ∘ₗ (C.sec p x.l).subtype) ((fi x s m).subset fun γ z => ⟨fun k => left_ne_zero_of_smul z ?_, right_ne_zero_of_smul z⟩)).trans
      (by simp [hf o m])
    simpa using sκ.sph.null (SingleObj.star P) _ (by simpa) 1 (by simp) (mem_when.2 (.inl k))

theorem IsCover.exists_collapse {ρ : Γ → (Y → ZMod p) → Y → ZMod p} (hρ : ∀ γ a y, ρ γ a y = a ((ι γ)⁻¹ • y)) (v : (𝔉.sys ρ S).Valid) (ok : ∀ s, 𝔉.ok s) (len : ∀ s, s.length ≠ D + 1 → κ s = 0)
    {X : Cx p (SingleObj Q)} {x : Lift X} (e : (𝔉.sys ρ S).Ch ≃+ Sp X) (pr : F.SphCo L⁻¹ q.toFunctor x 0 fun _ s a => e (Sys.of _ s a))
    {W} (β : (simplex p P J).cx.Tens (X.comap (SimplexObject.to J _ q)) W) :
    ∃ c : ∀ x, W.M x → (C.dg p).cx.M x, Sph (𝟭 _) (tens β (simplex p P J).lift (x.comap _)) (C.dg p).lift (-D) c ∧
      ∀ i y, C.MemAllCells i.l y → ∀ σ, σ ≠ [] → ∀ a ∈ S, C.val i y (c i (tg β i i.l (e (Sys.of _ σ a)))) =
        ez (fun s => ∑ᶠ γ, κ (s.map (Prod.map (ι γ • ·) id)) * (sg p i.l.length * a (ι γ • y))) i.l σ := by
  obtain ⟨H, _, l, r, j, eq, lj, rj, su, ext⟩ := exists_square ex
  obtain ⟨k, sk, hk⟩ := h.spherical ex lc C sκ null fin l r eq
  let a (x : SimplexObject J r) : Γ →* CategoryTheory.End x := ⟨⟨fun γ => ⟨j γ, by simp [rj]⟩, SimplexObject.Hom.ext j.map_one⟩, fun _ _ => SimplexObject.Hom.ext (j.map_mul ..)⟩
  have qu : IsQuot (SimplexObject.down J r) a := by
    refine ⟨fun x => ⟨⟨x.l, x.ne⟩, rfl⟩, ⟨fun ⟨g, m⟩ => ?_⟩, fun _ γ => SimplexObject.Hom.ext (rj γ), fun φ ψ z => ?_⟩
    · obtain ⟨g, rfl⟩ := su g; exact ⟨⟨g, m⟩, rfl⟩
    have z : r φ.g = r ψ.g := congrArg SimplexObject.Hom.g z
    obtain ⟨γ, e⟩ := (ker_iff ex (l ψ.g * (l φ.g)⁻¹)).1 (by simp [eq, z])
    exact ⟨γ, SimplexObject.Hom.ext (ext _ _ (by simp [a, lj, e]) (by simp [a, rj, z])), fun δ k => ex.inj (by simp [e, ← k, a, lj])⟩
  have cv (x) : (F.comap (SimplexObject.to J r l)).Covers x (a x) (𝔉.sys ρ S) :=
    ⟨v, fun γ => congrFun (show F.act (arr (l (j γ))) = _ from lj γ ▸ h.act γ), fun γ a => funext fun y => (h.map (l (j γ)) a y).trans (by simp [lj, hρ]),
      by simp [h.sub, ok], fun s a => by by_cases z : 𝔉.bd s <;> simp [h.null, z]⟩
  obtain ⟨f, sf, hf⟩ := (pr.pull (F.hom_comap (SimplexObject.to J r l))).ex
  replace sf := (sf.whisker (w := SimplexObject.down J r ⋙ SimplexObject.to J _ q) ⟨fun _ => (1 : Q), fun _ _ φ => show 1 * q (l φ.g) = q (r φ.g) * 1 by simp [eq]⟩).congr
    fun i z => one_mv (f i z)
  replace sf := (x.sph_comap (SimplexObject.to J _ q)).cancel_target (u := SimplexObject.down J r) (e := 0) (f := f) (fun _ => quasiIso_id)
    ⟨⟨sf.isMap.add, sf.isMap.deg, sf.isMap.nat⟩, sf.isMap.comm⟩ sf
  obtain ⟨Z, ⟨β'⟩⟩ : ∃ Z, Nonempty (((simplex p P J).comap (SimplexObject.down J r)).cx.Tens (F.comap (SimplexObject.to J r l)).cx Z) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨g, s, hg⟩ := Fam.Pairing.exists_sph (F := thick ((Act.smul P J).comap (SimplexObject.to J r r)) (F.comap (SimplexObject.to J r l))) (π := id) (μ := fun _ => .lsmul _ _)
    (F₁ := (simplex p P J).comap (SimplexObject.down J r)) (F₂ := F.comap (SimplexObject.to J r l))
    ⟨fun _ _ _ => rfl, fun φ => ZMod.map_smul (F.map _), fun _ => .smul, fun _ _ _ a _ _ m => by rw [List.map_id]; exact ZMod.smul_mem m a,
      fun _ _ _ a _ _ _ z => z.elim (fun z => by simp [show a = 0 by simpa using z]) fun m => by rw [List.map_id]; exact ZMod.smul_mem m a⟩ β'
  replace s := (s.post (n := -D) sk.sph).twist' (OrientedSphereDiagram.comap (SimplexObject.to J r l) L⁻¹)
  rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, ← tens_smul, ← (simplex p P J).comap_lift (SimplexObject.down J r)] at s
  obtain ⟨c, sc, hc⟩ := descend qu (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl) cv β β' (fun _ => e) sf (by simpa using hf) (s.comp (n := -D) ((C.dg p).sph_comap _))
  refine ⟨c, sc, qu.obj.forall.2 fun i y o σ n a m => ?_⟩
  have := hc i (vx p _ i.l) ((F.comap (SimplexObject.to J r l)).of i σ a)
  rw [hf i σ n a ((h.sub ..).2 m), List.map_id] at this
  refine (congrArg _ (this.trans ((congrArg _ (hg i i.l σ _ (simplex_sub.2 (.inl (List.Subset.refl _))) a ((h.sub ..).2 m))).trans (Shuffle.map_eilenbergZilber₂ ..)))).trans
    ((Shuffle.map_eilenbergZilber₂ (C.val _ y) ..).trans (Shuffle.eilenbergZilber_congr₂ fun s _ _ _ _ => ?_))
  refine (congrArg _ (sk.ev_of ((h.sub ..).2 (S.smul_mem _ m)))).trans ?_
  rw [List.map_id]
  split_ifs with z
  exacts [hk i y o s z _ (S.smul_mem _ m), (map_zero _).trans (by simp [len, z])]

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
