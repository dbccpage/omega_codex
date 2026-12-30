import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Exactness

namespace ArtinSoluble.R
open T2 Function Probing TensorProduct
variable {A G : Type} [CommRing A] [Group G]

namespace T2
variable {T N N' : T2 A} {f : T.Hom N} {g : N.Hom N'}

theorem Hom.IsQuasiIso.comp (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso where
  inj c h h' := hf.inj c h (hg.inj _ (by simp [← f.comm, h]) h')
  mid z c h := by
    obtain ⟨c, h1, rfl⟩ := hg.mid _ _ h
    obtain ⟨c, h2, rfl⟩ := hf.mid _ _ h1.symm
    exact ⟨c, h2, rfl⟩
  surj z := by
    obtain ⟨y, c, h⟩ := hg.surj z
    obtain ⟨x, c', h'⟩ := hf.surj y
    exact ⟨x, c + g.c c', by simp [h', h, g.comm, add_assoc]⟩

theorem Hom.IsQuasiIso.lift [Module.Projective A T.Z] (hg : g.IsQuasiIso) (hs : Surjective g.z) {k : T.Hom N'} (hk : k.IsQuasiIso) :
    ∃ f : T.Hom N, f.IsQuasiIso := by
  obtain ⟨z, hz⟩ := projMod (0 : A) T.Z _ _ g.z k.z (by simp) fun _ => hs _
  have inj : Injective (N.d.prod g.c) :=
    (injective_iff_map_eq_zero _).2 fun c h => hg.inj c (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨c, hc⟩ := exists_factor inj ((z ∘ₗ T.d).prod k.c) fun x => by
    simpa using hg.mid (z (T.d x)) (k.c x) (by rw [hz, k.comm])
  simp at hc
  refine ⟨⟨c, z, fun x => (hc x).1.symm⟩, fun x h (h' : c x = 0) => hk.inj x h (by rw [← (hc x).2, h', map_zero]),
    fun x y (h : z x = _) => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl, e⟩ := hk.mid x (g.c y) (by rw [← hz, h, g.comm])
    exact ⟨x, rfl, inj (by simp [hc, h, e])⟩
  · obtain ⟨x, y, h⟩ := hk.surj (g.z w)
    obtain ⟨y, e, -⟩ := hg.mid (z x - w) y (by simp [hz, h])
    exact ⟨x, y, by simp [e]⟩

@[reducible] def Hom.IsQuasiIso.toRes (hf : f.IsQuasiIso) : N.Res :=
  { P0 := Fin 0 → A, P1 := T.C, P2 := T.Z, d0 := 0, d1 := T.d, a1 := f.c, a2 := f.z, dd := by simp, a1_d0 := by simp
    comm := f.comm, inj := injective_of_subsingleton _, ex1 := fun x h h' => ⟨0, (hf.inj x h h').symm⟩, ex2 := hf.mid
    surj := hf.surj }

end T2

def Cplx.Matrix.From {ι σ : Type} [Preorder ι] [Preorder σ] {S : Cplx A G ι} {L : ι} (M : S.Matrix L) (N : Two A G σ)
    (a : σ) : Prop :=
  ∃ f : T2.Hom { C := Fin M.n1 → A, Z := Fin M.n2 → A, d := M.d } (N.obj a), f.IsQuasiIso ∧
    ∀ g, ∃ h : (Fin M.n2 → A) →ₗ[A] N.C.obj a, (∀ x, f.c (M.g1 g x) = N.C.ρ a g (f.c x) + h (M.d x)) ∧
      ∀ x, f.z (M.g2 g x) = N.Z.ρ a g (f.z x) + N.d.app a (h x)

variable {p : ℕ} [Fact p.Prime] {F : Frame G} [IsDirectedOrder F.ι] {P : Probing F.ι} {N N' : Two A G P.Stage}
  [IsAddTorsionFree A]

namespace Two.Raw
variable (hN : N.Raw p) (i : Bool) (E : Type) [AddCommGroup E] [Module A E]
include hN

theorem exists_matrix (h : ∀ a, ∃ (n1 n2 : ℕ) (d : (Fin n1 → A) →ₗ[A] Fin n2 → A)
    (f : T2.Hom { C := Fin n1 → A, Z := Fin n2 → A, d := d } (N.obj a)), f.IsQuasiIso) (L) :
    ∃ M : N.strict.bar.Matrix L, ∀ Q : P.Good L, M.From N (st Q) := by
  have t1 L := (hN.tf L).1; have t2 L := (hN.tf L).2
  obtain ⟨n1, n2, d, k, hk⟩ := h (st (default : P.Good L))
  obtain ⟨f, hf⟩ := ((hN.isQis L).π default).lift ((hN.isQis L).surj _) hk
  have γ g := Over.some (N.dρ L g).ho hf.toRes hf.toRes
  let push g {T : T2 A} {k : (N.diag L).ho.Hom T} (hk : k.IsQuasiIso) (r : T.Hom T) (e : k.comp (N.dρ L g).ho = r.comp k) :
      Over r (hk.comp hf).toRes (hk.comp hf).toRes :=
    ⟨⟨(γ g).φ0, (γ g).φ1, (γ g).φ2, (γ g).comm0, (γ g).comm1⟩, k.c ∘ₗ (γ g).h,
      fun x => (congrArg k.c ((γ g).e1 x)).trans ((map_add _ _ _).trans (congrArg₂ _ (congrArg (·.c (f.c x)) e) rfl)),
      fun x => (congrArg k.z ((γ g).e2 x)).trans ((map_add _ _ _).trans (congrArg₂ _ (congrArg (·.z (f.z x)) e) (k.comm _)))⟩
  have hq := (hN.quasiIso_toStrict L).comp hf
  have φ := Over.some (.id _) hq.toRes (Bar.res (N.strict.obj L))
  have bij := (φ.cone T2.Hom.id_quasiIso).2
  refine ⟨⟨n1, n2, d, φ.φ1, φ.φ2, φ.comm1, fun E _ _ x y hx e => ?_, fun E _ _ z hz => ?_, fun g => (γ g).φ1,
    fun g => (γ g).φ2, fun g => (γ g).comm1, fun g => ?_⟩, fun Q => ⟨_, ((hN.isQis L).π Q).comp hf, fun g => ?_⟩⟩
  · obtain ⟨w, hw⟩ := (hq.toRes.cl1_eq_zero_iff E ⟨x, hx⟩).1 <|
      (map_eq_zero_iff _ (bij true E).1).1 ((Res.cl1_eq_zero_iff E _ _).2 ⟨y, e.symm⟩)
    obtain rfl : 0 = x := by simpa using hw
    obtain ⟨v, hv⟩ := (bij false E).2.comp (hq.toRes.cl0 E).surjective (Res.cl0 E _ ⟨y, e.symm.trans (map_zero _)⟩)
    have : φ.φ0.rTensor E v.1 = y := congrArg Subtype.val hv
    exact ⟨rfl, by rw [← this, Subsingleton.elim v.1 0, map_zero]⟩
  · obtain ⟨x, hx⟩ := (bij true E).2.comp (hq.toRes.cl1_surjective E) (Res.cl1 E _ ⟨z, hz⟩)
    obtain ⟨y, hy⟩ := (Res.cl1_eq_iff E _ _ _).1 hx.symm
    exact ⟨x.1, y, x.2, eq_add_of_sub_eq' hy.symm⟩
  · obtain ⟨r, t, -, e⟩ := ((Bar.hom (N.strict.ρ L g)).comp φ).homotopic
      (φ.comp (push g (hN.quasiIso_toStrict L) (N.strict.ρ L g) rfl)) rfl (projMod 0 _) fun x => zero_smul A x
    exact ⟨r, t, LinearMap.congr_fun e⟩
  · let ψ := push g ((hN.isQis L).π Q) (N.ρ (st Q) g) rfl
    exact ⟨ψ.h, ψ.e1, ψ.e2⟩

theorem good (hF : F.Ok p) {𝔫 : Ideal A} (hp : (p : A) ∈ 𝔫)
    (hs : ∀ {a : P.Stage}, F.Bot a.L a.L → (N.obj a).free.Spans 𝔫) : N.strict.bar.Good F 𝔫 := by
  have t1 L := (hN.tf L).1
  have t2 L := (hN.tf L).2
  have n2 := Sys.Nice.fr hF (N := N.strict) (Φ := Fn.Z A) (hN.nice hF).2
  have n1 := (n2.prod hF (Ψ := Fn.C A) (hN.nice hF).1).fr hF
  refine ⟨(n1.nice_sys_bar_degree_zero hF).good hF (fun L => ?_) hp, n1.good hF (fun _ => Fr.flat) hp, n2.good hF (fun _ => Fr.flat) hp,
    fun {B} b => ?_⟩
  · obtain ⟨R, h, _, _⟩ := hN.perf (st (default : P.Good L))
    exact ((hN.quasiIso_toStrict L).flat_iff (free _) (Bar.res _)).1 ((((hN.isQis L).π default).flat_iff (free _) R).2 h)
  · exact ((hN.quasiIso_toStrict B).spans_iff (free _) (Bar.res _) 𝔫).1
      ((((hN.isQis B).π default).spans_iff (free _) (free _) 𝔫).2 (hs b))

noncomputable def ofHo (L) : (tor A i E).obj (N.diag L).ho ≃ₗ[A] (Bar.res (N.strict.obj L)).H i E :=
  .ofBijective (Res.cmp i E _ ∘ₗ (tor A i E).map (N.toStrict L)) <| by
    have t1 L := (hN.tf L).1; have t2 L := (hN.tf L).2
    exact (Res.cmp_bijective _ i E).comp ((hN.quasiIso_toStrict L).tor i E)

noncomputable def toStage {L} (Q : P.Good L) : (Bar.res (N.strict.obj L)).H i E ≃ₗ[A] (tor A i E).obj (N.obj (st Q)) :=
  (hN.ofHo i E L).symm ≪≫ₗ .ofBijective _ (((hN.isQis L).π Q).tor i E)

theorem toStage_cmp {L} (Q : P.Good L) (x) :
    hN.toStage i E Q (Res.cmp i E _ ((tor A i E).map (N.toStrict L) x)) = (tor A i E).map ((N.diag L).π Q) x :=
  congrArg ((tor A i E).map _) ((hN.ofHo i E L).symm_apply_apply x)

theorem exists_ho {L} (x : (Bar.res (N.strict.obj L)).H i E) :
    ∃ y, Res.cmp i E _ ((tor A i E).map (N.toStrict L) y) = x := (hN.ofHo i E L).surjective x

theorem toStage_map (hN' : N'.Raw p) {L L' m} (f : Diag.Hom m (N.diag L) (N'.diag L'))
    (a : (N.strict.obj L).Hom (N'.strict.obj L')) (h : a.comp (N.toStrict L) = (N'.toStrict L').comp f.ho) (Q x) :
    hN'.toStage i E Q ((Bar.hom a).H i E x) = (tor A i E).map (f.app Q) (hN.toStage i E (m.1 Q) x) := by
  obtain ⟨y, rfl⟩ := hN.exists_ho i E x
  rw [toStage_cmp, Over.H_cmp, Fn.map_map, h, ← Fn.map_map, toStage_cmp, Fn.map_map, Fn.map_map]; rfl

theorem toStage_le {L} {Q Q' : P.Good L} (h : Q ≤ Q') (x) :
    hN.toStage i E Q' x = (tor A i E).map (N.res (st_le h)) (hN.toStage i E Q x) := by
  obtain ⟨y, rfl⟩ := hN.exists_ho i E x
  rw [toStage_cmp, toStage_cmp, Fn.map_map]
  have key {M M' : T2 A} (f g : M.Hom M') (k : M.Z →ₗ[A] M'.C) (h1 : ∀ x, k (M.d x) = g.c x - f.c x)
      (h2 : ∀ x, M'.d (k x) = g.z x - f.z x) y : (tor A i E).map f y = (tor A i E).map g y :=
    let φ := Over.some g M.free M'.free
    (Over.some f M.free M'.free).H_unique (f' := f) ⟨φ.toChain, φ.h + k ∘ₗ M.free.a2,
      fun x => by simp [φ.e1, Res.comm, h1]; abel, fun x => by simp [φ.e2, h2]; abel⟩ rfl y
  exact key ((N.diag L).π Q') ((N.res (st_le h)).comp ((N.diag L).π Q))
    ⟨⟨fun z => z.1.2 Q Q' ⟨h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun _ => rfl) (fun z => z.2.1 Q Q' h) y

noncomputable def realises {Ω : Type} {act : G → Ω → Ω} {dom : F.ι → Ω → Prop} {ok : F.ι → (Ω → E) → Prop}
    {Z : Sys A G F.ι} {null : ∀ B, Z.obj B → Prop} (cl : ∀ L, Z.obj L →ₗ[A] (Bar.res (N.strict.obj L)).H i E)
    (surj : ∀ L, Surjective (cl L)) (ker : ∀ L x, cl L x = 0 ↔ null L x)
    (res : ∀ {L L'} (h : L ≤ L') x, cl L' (Z.res h x) = (Bar.hom (N.strict.res h)).H i E (cl L x))
    (ρ : ∀ L g x, cl L (Z.ρ L g x) = (Bar.hom (N.strict.ρ L g)).H i E (cl L x))
    (anti : ∀ {L L'}, L ≤ L' → ∀ ω, dom L' ω → dom L ω)
    (R : Realises (F.stages P) (N.sys (tor A i E)) (fun _ x => x = 0) E act (fun a => dom a.L) fun a => ok a.L) :
    Realises F Z null E act dom ok where
  j B := R.j (st (default : P.Good B)) ∘ₗ (hN.toStage i E default).toLinearMap ∘ₗ cl B
  condition_apply_j {B} b _ := R.condition_apply_j (B := st (default : P.Good B)) b _
  surj {B} b f h := ((hN.toStage i E default).surjective.comp (surj B)).exists.1 (R.surj (B := st (default : P.Good B)) b f h)
  null_iff {B} b x :=
    ((hN.toStage i E default).map_eq_zero_iff.trans (ker B x)).symm.trans (R.null_iff (B := st (default : P.Good B)) b _)
  j_res {B B'} h b b' x ω hω := by
    obtain ⟨Q, l, l'⟩ := exists_ge_ge ((P.down h).1 default) default
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [res, hN.toStage_map i E hN (N.diagramRestriction h) _ rfl]
    refine (R.j_res (down_le h default) b b' _ ω hω).trans ?_
    have hω := anti h ω hω
    refine (R.j_res (st_le l) b b _ ω hω).symm.trans (.trans ?_ (R.j_res (st_le l') b b _ ω hω))
    exact congrArg (R.j (st Q) · ω) ((hN.toStage_le i E l _).symm.trans (hN.toStage_le i E l' _))
  j_ρ {B} b g hg g' hl x ω hω := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [ρ, hN.toStage_map i E hN (N.dρ B g') _ rfl]
    exact R.j_ρ (B := st (default : P.Good B)) b g hg g' hl _ ω hω

end Two.Raw

theorem Tri.exists_complexes [TopologicalSpace G] (hF : F.Ok p) (anti : Antitone F.grp) {𝔫 : Ideal A}
    (hp : (p : A) ∈ 𝔫) {N : Tri A G P.Stage} (h : N.Raw p) (T : Tri.Truth (F.stages P) 𝔫 N) :
    ∃ C : Complexes F 𝔫, ∀ t (a : P.Stage), (C.matrix t a.L).From (N.S t) a := by
  choose M hM using fun t => (h.S t).exists_matrix (h.matrix t)
  have ex t L := (h.S t).exact h.X (h.Y t) (h.exactC t) (h.exactZ t) L
  have e2 t L := (ex t L).2.fr
  have e1 t L := ((e2 t L).prod (ex t L).1).fr
  have e0 t L := (e1 t L).mapsToShortExact_bar_degree_zero
  let r0 {N : Two A G P.Stage} (hN : N.Raw p) {Ω : Type} {act : G → Ω → Ω} {dom ok} :=
    hN.realises false (A ⧸ 𝔫) (act := act) (dom := dom) (ok := ok) (Z := (N.strict.bar.tensor (A ⧸ 𝔫)).d0.ker)
      (null := fun _ x => x = 0) (fun L => ((Bar.res (N.strict.obj L)).cl0 _).toLinearMap)
      (fun _ => LinearEquiv.surjective _) (fun _ _ => LinearEquiv.map_eq_zero_iff _) (fun _ _ => rfl) fun _ _ _ => rfl
  let r1 {N : Two A G P.Stage} (hN : N.Raw p) {Ω : Type} {act : G → Ω → Ω} {dom ok} :=
    hN.realises true (A ⧸ 𝔫) (act := act) (dom := dom) (ok := ok) (Z := (N.strict.bar.tensor (A ⧸ 𝔫)).d1.ker)
      (fun L => (Bar.res (N.strict.obj L)).cl1 _) (fun L => (Bar.res (N.strict.obj L)).cl1_surjective _)
      (fun L => (Bar.res (N.strict.obj L)).cl1_eq_zero_iff _) (fun _ _ => rfl) fun _ _ _ => rfl
  have loc t i B := h.X.toStage_map i (A ⧸ 𝔫) (h.Y t) ((N.loc t).diag B) ((N.loc t).strict.app B) rfl default
  refine ⟨{
    X := N.X.strict.bar
    S := fun t => (N.S t).strict.bar
    Y := fun t => (N.Y t).strict.bar
    inc := fun t => (N.inc t).strict.bar
    loc := fun t => (N.loc t).strict.bar
    goodX := h.X.good hF hp T.spanX
    goodS := fun t => (h.S t).good hF hp (T.spanS t)
    goodY := fun t => (h.Y t).good hF hp (T.spanY t)
    exact0 := fun t => ⟨fun L => (e0 t L).1, fun L => (e0 t L).2.1, fun L => (e0 t L).2.2⟩
    exact1 := fun t => ⟨fun L => (e1 t L).1, fun L => (e1 t L).2.1, fun L => (e1 t L).2.2⟩
    exact2 := fun t => ⟨fun L => (e2 t L).1, fun L => (e2 t L).2.1, fun L => (e2 t L).2.2⟩
    matrix := M
    truthX := ⟨r0 h.X (fun _ _ h => h) T.X0, r1 h.X (fun l _ h => ⟨anti l h.1, h.2⟩) T.X1⟩
    truthY := fun t => ⟨r0 (h.Y t) (fun _ _ h => h) (T.Y0 t),
      r1 (h.Y t) (fun l _ h => ⟨h.1, h.2.1, anti l h.2.2.1, h.2.2.2⟩) (T.Y1 t), fun {B} b x v hv => ?_, fun {B} b x ω hω => ?_⟩
    truthS := fun t B B' l b b' x hx e => ?_ }, fun t a => hM t a.L ⟨a.Q, a.good⟩⟩
  · exact (congrArg ((T.Y0 t).j _ · v) (loc t false B ((Bar.res (N.X.strict.obj B)).cl0 _ x))).trans
      (T.loc0 t (B := st (default : P.Good B)) b _ v hv)
  · exact (congrArg ((T.Y1 t).j _ · ω) (loc t true B ((Bar.res (N.X.strict.obj B)).cl1 _ x))).trans
      (T.loc1 t (B := st (default : P.Good B)) b _ ω hω)
  · refine ((Bar.res ((N.S t).strict.obj B)).cl1_eq_zero_iff _ ⟨x, hx⟩).1 <|
      ((h.S t).toStage true _ ((P.down l).1 default)).map_eq_zero_iff.1 <|
      (map_eq_zero_iff _ (T.S t (down_le l default) b b')).1 ?_
    refine ((h.S t).toStage_map true _ (h.S t) ((N.S t).diagramRestriction l) ((N.S t).strict.res l) rfl default _).symm.trans ?_
    exact (LinearEquiv.map_eq_zero_iff _).2 ((Res.cl1_eq_zero_iff _ _ _).2 e)

end ArtinSoluble.R
