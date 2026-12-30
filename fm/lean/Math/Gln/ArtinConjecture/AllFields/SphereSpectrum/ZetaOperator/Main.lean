import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator.CorrespondenceFibre
import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator.PushforwardCocycle
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.Pullback
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.HermitianTwist
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.ZetaOperator₂
open CategoryTheory Ch ArtinAllFields.Cx Function
open scoped TensorProduct Classical
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R G J : Type} [Field K] [NumberField K] [CommRing R] [Group G] [MulSemiringAction G K] [SmallCategory J]
  {X : Side p K} {S : Set (Pl K)} (h : IsGalLev G X S)

variable (p N S) in
def schwartzOnInvertibles : Submodule (ZMod p) (ArtinAllFields.Cx.Mat K N N → ZMod p) :=
  ⟨⟨⟨{t | Lc.IsSch (Ab.invs N S) t}, Lc.IsSch.add⟩, .const _, .zero, by simp⟩, fun r _ t => t.comp (r • ·) (smul_zero r)⟩

instance : MeanClosed p (schwartzOnInvertibles p N S : Set (ArtinAllFields.Cx.Mat K N N → ZMod p)) := ⟨fun v m =>
  have : mean v ∈ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (ArtinAllFields.Cx.Mat K N N) : Set _) := MeanClosed.mem v fun k => ⟨(m k).1, (m k).2⟩
  ⟨this.1, this.2, fun y n => (m 0).3 fun z => n (mean_eq_zero (v := (v · y)) 0 z)⟩⟩

include h in
variable (N) in
theorem exists_rep : ∃ ρ : OrientedSphereDiagram.ModPRepresentation p (OrientedSphereDiagram.Sym₂ N K G) (schwartzOnInvertibles p N S), OrientedSphereDiagram.ActsByMeans ρ ∧
    ∀ g t (y : ArtinAllFields.Cx.Mat K N N), (ρ g t).1 (X.mvMat g.1 (y.map (finiteAdeleEmbeddingMap (gal K g.2)))) = t.1 y := by
  have c (σ : G) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y : ArtinAllFields.Cx.Mat K N N) :
      (X.mvMat γ y).map (finiteAdeleEmbeddingMap (gal K σ)) = X.mvMat (generalLinearEmbeddingMap (gal K σ) γ.1, generalLinearEmbeddingMap (gal K σ) γ.2) (y.map (finiteAdeleEmbeddingMap (gal K σ))) := by
    simp only [Side.mvMat, Matrix.map_mul, ← adelicGeneralLinearMap_emb (h.side σ)]; rfl
  obtain ⟨_, e⟩ : ∃ _ : MulAction (OrientedSphereDiagram.Sym₂ N K G) (ArtinAllFields.Cx.Mat K N N), ∀ (g : OrientedSphereDiagram.Sym₂ N K G) (y : ArtinAllFields.Cx.Mat K N N), g • y = X.mvMat g.1 (y.map (finiteAdeleEmbeddingMap (gal K g.2))) :=
    ⟨{ smul g y := X.mvMat g.1 (y.map (finiteAdeleEmbeddingMap (gal K g.2)))
       one_smul y := (Ab.mvMat_one X _).trans (Matrix.ext (by simp))
       mul_smul g k y := (Ab.mvMat_mul X ..).trans (congrArg (X.mvMat g.1) (.trans (congrArg _ (Matrix.ext fun _ _ => (EquivariantOperator.finiteAdeleEmbeddingMap_gal_mul ..).symm)) (c ..).symm)) }, fun _ _ => rfl⟩
  have : ContinuousConstSMul (OrientedSphereDiagram.Sym₂ N K G) (ArtinAllFields.Cx.Mat K N N) := ⟨fun g => by
    simp only [e]; exact (continuous_const.matrix_mul (continuous_id.matrix_map (continuous_finiteAdeleEmbeddingMap _))).matrix_mul continuous_const⟩
  have m (g : OrientedSphereDiagram.Sym₂ N K G) (t : schwartzOnInvertibles p N S) : (fun y => t.1 (g⁻¹ • y)) ∈ schwartzOnInvertibles p N S := by
    refine ⟨t.2.1.comp_continuous (continuous_const_smul _), t.2.2.comp_homeomorph (.smul g⁻¹), fun y n => ?_⟩
    obtain ⟨a, r⟩ := exists_rel h (t.2.3 n)
    rw [← smul_inv_smul g y, e, Ab.moveMatrix_mem_invertibles_iff]
    exact ArtinAllFields.Cx.Tr.Rel.invOn (g := adelicGeneralLinearMap (gal K g.2) a) ((EquivariantOperator.idem_eq_iff g.2 h _ _).2 r)
  exact ⟨⟨⟨fun g => ⟨⟨fun t => ⟨_, m g t⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩, fun _ _ => rfl,
    fun g t y => congrArg t.1 (by rw [← e, inv_smul_smul])⟩

theorem alexanderWhitney_eq_sum {I M : Type} [AddCommGroup M] (m : List I → List I → M) (s) : Shuffle.AlexanderWhitney m s = ∑ k ∈ Finset.range s.length, m (s.take (k + 1)) (s.drop k) := by
  induction s generalizing m with
  | nil => rfl
  | cons x s i => rw [Shuffle.AlexanderWhitney, i, List.length_cons, Finset.sum_range_succ', add_comm]; rfl

theorem cup_val {Γ I I' M A B : Type} [AddCommGroup M] [Module R M] {P : Submodule R M} (Φ : Sys R Γ I M) (n) (c : List (I × I') → A → P)
    (k : List (I × I') → B → M) (a b) (e : ∀ s, s.length = n + 1 → (c s a).1 = k s b) (r) :
    cup n (fun s x => Φ.of (s.map Prod.fst) x.1) c r a = cup n (fun s => Φ.of (s.map Prod.fst)) k r b := by
  by_cases l : r.length - n = 0
  · simp [cup, l]
  · exact congrArg (Φ.of _) (e _ (by simp only [List.length_drop]; omega))

theorem tmul_null {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (ZMod p) A] [Module (ZMod p) B] (P : Prop) (a : A) (b : B)
    (h : a ∈ (⨆ _ : P, ⊤ : AddSubgroup A) ∨ b = 0) : a ⊗ₜ[ZMod p] b ∈ (⨆ _ : P, ⊤ : AddSubgroup _) := by
  by_cases P <;> rcases h with h | h <;> simp_all

section
variable {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)] [∀ j, Mean p (W j)] [∀ j, Module (ZMod p) (W j)]
  (V : Vals N K R G W) [∀ j, MeanClosed p (coef S (cong p K N) (V.π j) : Set (GA K N → W j))]

abbrev toSym : V.galoisDiagramAction.Tot ⥤ SingleObj (OrientedSphereDiagram.Sym₁ N K G) where
  obj _ := .star _
  map a := SemidirectProduct.mk a.1 (V.σ a.2)
  map_id _ := SemidirectProduct.ext rfl (V.σ_id _)
  map_comp _ _ := SemidirectProduct.ext rfl (V.σ_comp _ _)

abbrev big := (fibreSystemDiagram N h).along (toSym V)

abbrev toTgt : (big h V).Tot ⥤ V.galoisDiagramAction.Tot := (big h V).totMap V.galoisDiagramAction V.galoisDiagramAction.base (.id _) fun _ _ => rfl

abbrev toSym₂ : (big h V).Tot ⥤ SingleObj (OrientedSphereDiagram.Sym₂ N K G) where
  obj _ := .star _
  map a := SemidirectProduct.mk (a.1, a.2.1) (V.σ a.2.2)
  map_id _ := SemidirectProduct.ext rfl (V.σ_id _)
  map_comp _ _ := SemidirectProduct.ext rfl (V.σ_comp _ _)

abbrev bigVals : Vals N K R G fun x : (big h V).Tot => W x.j.j where
  π _ := V.π _
  σ a := V.σ a.2.2
  map a := V.map a.2.2
  σ_comp _ _ := V.σ_comp _ _
  map_id _ := V.map_id _
  map_comp _ _ := V.map_comp _ _
  mem _ := V.mem _

abbrev vx : Act V.galoisDiagramAction.Tot (SubspaceFlagVertex K N × G) := (baseAct N K G).comap (toSym V)

abbrev vx₂ : Act (big h V).Tot (SubspaceFlagVertex K N × SubspaceFlagVertex K N × G) :=
  ⟨fun a v => ((big h V).cover.act a v.1, (vx V).act a.2 v.2), fun _ _ => Prod.ext ((big h V).cover.act_id ..) ((vx V).act_id _ _),
    fun _ _ _ => Prod.ext ((big h V).cover.act_comp ..) ((vx V).act_comp _ _ _)⟩

theorem bd₁ : (big h V).cover.toAct.IsBd (tits K N).bd := ⟨ArtinAllFields.Ch.Cut.valid_tits.bd_anti, fun a s b => by
  have := ArtinAllFields.Ch.Cut.valid_tits.bd_act a.1 _ ((bd_vertexEmbeddingMap (gal K (V.σ a.2.2)) s).2 b)
  rwa [List.map_map] at this⟩

theorem bd₂ : (vx₂ h V).IsBd fun r => (tits K N).bd (r.map Prod.fst) := ⟨fun _ _ l => (bd₁ h V).anti (List.map_subset _ l), fun a s b => by
  have := (bd₁ h V).act a _ b
  rw [List.map_map] at this ⊢; exact this⟩

def schwartzFibreDiagram : MeanDiagram p fun _ : (big h V).Tot => OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S) := (big h V).cover.toMeanDiagram.restrict (fun _ => OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S))
  fun a ψ m => (fib_sub (X := X) _).le ((big h V).cover.sub_act a [default] nofun ψ ((fib_sub _).ge m))

variable {V} (me : V.HasMeans p)

def coefs : MeanDiagram p fun x : V.galoisDiagramAction.Tot => coef S (cong p K N) (V.π x.j) :=
  (me.sourceSystemDiagram h).cover.toMeanDiagram.restrict (fun x => coef S (cong p K N) (V.π x.j)) fun a => (me.sourceSystemDiagram h).cover.sub_act a [(default, 1)] nofun

variable [NumberField.IsTotallyComplex K] [Algebra ℤ_[p] R] [Algebra (ZMod p) R] [StableData p] [Stable p] {la : (Af K)ˣ → R}

variable (V) in
def twist : OrientedSphereDiagram p (big h V).Tot := OrientedSphereDiagram.comap ((fibreSystemDiagram N h).fromAlong (toSym V)) (OrientedSphereDiagram.comap (toFst N h) (OrientedSphereDiagram.hermTw p N K G)⁻¹)

theorem exists_cap {k : Type} [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] {e : EqKer N K k G} (he : (eqSite N k G X S).IsCochain e)
    (sph : OrientedSphereDiagram.IsSphKer X S e) (ι : k →+* R) (mι : ∀ j, IsMean₂ p fun (a : k) (w : W j) => ι a • w) (ch : (p : R) = 0) (cl : IsClassFn S la)
    (inv : ∀ (σ : G) x, la (ideleMap (gal K σ) x) = la x) (ml : ∀ j x, IsMean p fun w : W j => la x • w) :
    ∃ η : ∀ x : (big h V).Tot, List (SubspaceFlagVertex K N × SubspaceFlagVertex K N × G) → OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S) ⊗[ZMod p] coef S (cong p K N) (V.π x.j.j) →
      (X.sys (coef S (cong p K N) (V.π x.j.j)) ∅).Ch,
      ((bd₂ h V).fam ((schwartzFibreDiagram h V).tensor ((coefs h me).comap (big h V).base))).SphCo (twist h V) ((big h V).base ⋙ V.galoisDiagramAction.base) ((me.layerChainDiagram h ∅).lift 1)
      (0 - (dimX K N - 1 : ℕ)) η ∧ ∀ x r ψ f, η x r (ψ ⊗ₜ f) = cup (dimX K N - 1) (fun r => (X.sys (coef S (cong p K N) (V.π x.j.j)) ∅).of (r.map Prod.fst))
        (eqPush fun s U => ι (e s U)) r fun z => ψ.1 (pt p S z) • X.zetaKernel S (cong p K N) stdTest la f.1 z := by
  obtain ⟨ρ, mn, hρ⟩ := exists_rep N h
  have s := sph _ ρ (schwartzOnInvertibles p N S).subtype mn (fun _ => rfl) (·.2) hρ
  have s' := s.sph.pull (E := .bar (vx₂ h V) ((MeanDiagram.ofRep ρ mn).comap (toSym₂ h V))) (w := toSym₂ h V) (π := fun v => ⟨(v.1.g, v.2.1.g), v.2.2⟩)
    (f := fun _ _ t => t) ⟨fun _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => id, by intros; exact sub_self _, by intros; exact sub_self _,
      by intros; exact sub_self _, by intros; exact sub_self _⟩
  obtain ⟨c, sc, hc⟩ := exists_push (V := bigVals h V) (γ₁ := (·.1)) (γ₂ := (·.2.1)) (U₁ := (coefs h me).comap (toTgt h V))
    (U₂ := (coefs h me).comap (big h V).base) (T := (MeanDiagram.ofRep ρ mn).comap (toSym₂ h V)) (Y := schwartzFibreDiagram h V)
    (ε := .mk' (fun ψ z => ψ.1 (pt p S z)) fun _ _ => rfl) (B := vx₂ h V) (μ := fun r => e (r.map fun v => ((v.1.g, v.2.1.g), v.2.2)))
    h ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ ch cl inv (fun _ => ml _) (fun _ => .rfl)
    (fun a => hρ ((toSym₂ h V).map a)) (fun _ => rfl)
    (fun a ψ z m => by
      have (γ) (q : OrientedSphereDiagram.Sym₁ N K G) : mv X q⁻¹ ((X.emb γ)⁻¹ • pt p S (X.mv (γ, q.1) (EquivariantOperator.galPt q.2 z))) = pt p S z := by
        rw [pt_mv h γ q m, inv_smul_smul, mv_mv h, inv_mul_cancel, mv_one h]
      exact congrArg ψ.1 (this a.1 ⟨a.2.1, V.σ a.2.2⟩))
    (fun _ ψ _ => smul_zker_mem_tests h ch cl ψ.2) ι (fun _ => mι _) (fun _ => he.dist _ trivial)
    (s'.congr fun _ _ _ _ _ => by simp only [List.map_map, Algebra.algebraMap_eq_smul_one]; rfl)
  have t := ((me.layerChainDiagram h ∅).sphCo 1).pull (E := (bd₂ h V).fam ((coefs h me).comap (toTgt h V))) (w := toTgt h V) (π := Prod.fst) (f := fun _ _ f => f.1)
    ⟨fun _ _ => rfl, fun _ _ _ f _ => f.2, fun x r _ f _ z => by
      by_cases b : (tits K N).bd (r.map Prod.fst)
      · exact Ab.null_of_bd X (coef S (cong p K N) (V.π x.j.j)) b _
      · obtain rfl : f = 0 := by simpa only [iSup_neg b, AddSubgroup.mem_bot] using z
        exact zero_mem _,
      by intros; exact fun _ _ => sub_self _, by intros; exact fun _ _ => sub_self _, by intros; exact fun _ _ => sub_self _, by intros; exact fun _ _ => sub_self _⟩
  have one : OrientedSphereDiagram.comap (toTgt h V) 1 = twist h V * OrientedSphereDiagram.comap (toSym₂ h V) (Pic.comap OrientedSphereDiagram.symFst (OrientedSphereDiagram.hermTw p N K G)) := by
    rw [map_one, twist, Pic.comap, ← OrientedSphereDiagram.comap_comp, ← OrientedSphereDiagram.comap_comp]
    exact (map_mul_eq_one (OrientedSphereDiagram.comap (toSym₂ h V ⋙ OrientedSphereDiagram.symFst.toFunctor)) (inv_mul_cancel (OrientedSphereDiagram.hermTw p N K G))).symm
  rw [one] at t
  exact ⟨_, (bd₂ h V).cap sc t, fun x r ψ f => cup_val _ _ _ _ _ _ (fun s l => hc x s l ψ f) r⟩

set_option maxHeartbeats 800000 in
theorem sph_of_cap {f} (hf : IsEqFund (N := N) (G := G) X f) 
    {η : ∀ x : (big h V).Tot, List (SubspaceFlagVertex K N × SubspaceFlagVertex K N × G) → OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S) ⊗[ZMod p] coef S (cong p K N) (V.π x.j.j) →
      (X.sys (coef S (cong p K N) (V.π x.j.j)) ∅).Ch} {θ : ∀ j, List (SubspaceFlagVertex K N × SubspaceFlagVertex K N × G) → (Pt N N K → W j) → (X.sys (coef S (cong p K N) (V.π j)) ∅).Ch}
    (hη : ((bd₂ h V).fam ((schwartzFibreDiagram h V).tensor ((coefs h me).comap (big h V).base))).SphCo (twist h V) ((big h V).base ⋙ V.galoisDiagramAction.base) ((me.layerChainDiagram h ∅).lift 1)
      (0 - (dimX K N - 1 : ℕ)) η) (eq : ∀ x r ψ f, η x r (ψ ⊗ₜ f) = θ x.j.j r fun z => ψ.1 (pt p S z) • X.zetaKernel S (cong p K N) stdTest la f.1 z) :
    (me.sourceSystemDiagram h).cover.SphCo 1 V.galoisDiagramAction.base ((me.layerChainDiagram h ∅).lift 1) 0 fun x s φ =>
      (tits K N).pull (dimX K N - 1) f (fun v z => (X.zetaLattice S (cong p K N) v.1 z, v.2)) (θ x.j) s (X.zetaKernel S (cong p K N) stdTest la φ) := by
  have good (v : SubspaceFlagVertex K N × G) (y : CorrespondenceFibre₆ p N S) : lat X v y ∈ Prod.fst ⁻¹' X.good := X.coset_good (isLv_congruence_group (p := p)).isOpen le_rfl _
  have fib (γ : GeneralLinearOver K N) (v : SubspaceFlagVertex K N × G) (u : _ → ZMod p) := funext fun y : CorrespondenceFibre₆ p N S => congrArg u (lat_smul (X := X) v γ y)
  have P := PoincareDuality₃.IsSpace.sphCo (ℓ := lat X) (isSpace N h) (PoincareDuality₃.isSphere_hermTw p N K h.odd) (baseAct N K G) hf.fund.1 lat_lc good fib
    fun (q : OrientedSphereDiagram.Sym₁ N K G) s t => funext fun y => congrArg Int.cast ((hf.gal q.2 _ _).symm.trans (by
      simp only [List.map_map, comp_def, ← lat_mv h q, mv_mv h, mul_inv_cancel, mv_one h]))
  obtain ⟨g, hg, s⟩ := (big h V).exists_pull (X := coefs h me) (μ := fun _ => TensorProduct.mk _ _ _) ((fibreSystemDiagram N h).sphCo_along P (toSym V))
    (Fam.hom_toSub (fun _ => OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) (CorrespondenceFibre₆ p N S)) (big h V).cover ((bd₁ h V).fam (schwartzFibreDiagram h V)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => trivial)
      (fun m => (fib_sub _).le m) fun _ _ ψ z => (fib_null.1 z).elim (fun b => AddSubgroup.mem_iSup_of_mem b trivial) fun z => Submodule.coe_eq_zero.1 z ▸ zero_mem _)
    (E := (bd₂ h V).fam ((schwartzFibreDiagram h V).tensor ((coefs h me).comap (big h V).base)))
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => .tmul, fun _ _ _ _ _ _ _ => trivial, fun _ r _ ψ _ φ _ z => by rw [List.map_id]; exact tmul_null _ ψ φ z⟩ hη
  replace s := s.pull (Fam.hom_toSub (fun x : V.galoisDiagramAction.Tot => coef S (cong p K N) (V.π x.j)) (me.sourceSystemDiagram h).cover _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => trivial) id fun _ _ a z => show a = 0 from Subtype.ext z)
  rw [map_one, add_sub_cancel] at s
  refine Fam.SphCo.congr s (fun _ _ => rfl) fun x u ne φ m => ?_
  rw [List.map_id, alexanderWhitney_eq_sum, toSub_eq (S := coef S (cong p K N) (V.π x.j)) m]
  refine Finset.sum_congr rfl fun k l => ?_
  obtain ⟨mem, fin⟩ := PoincareDuality₃.IsSpace.finite (ℓ := lat X) (isSpace N h) hf.fund.1 lat_lc good fib (s := u.take (k + 1)) (by simpa using ne)
  rw [show ((u.drop k).length : ℤ) - 1 = (u.length - (k + 1) : ℕ) by rw [List.length_drop]; have := Finset.mem_range.1 l; omega, ← Nat.cast_mul,
    Units.smul_def, Int.coe_negOnePow_natCast]
  refine congrArg _ ((map_finsum _ (fin.subset fun o n => ?_)).trans (finsum_congr fun o => ?_))
  · refine not_forall.1 fun z => n ?_
    simp only [z, zero_smul]; exact (fibSys N X S).isCo_of.null _ _ (zero_mem _) (zero_mem _)
  simp only [zsmul_one]
  refine (hg x _ _ _ _ ((fib_sub _).ge (mem _))).trans (congrArg (ez · _ _) (funext fun r => (eq ..).trans (congrArg _ (funext fun z => ?_))))
  rw [toSub_eq (mem _)]
  by_cases i : z.2 ∈ Ab.invs N S
  · simp only [lat_pt h _ i, Int.cast_smul_eq_zsmul]
  · simp only [Ab.zker_eq_zero_of_not_mem_invs i, smul_zero]
end

theorem isSphZeta [NumberField.IsTotallyComplex K] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] [StableData p] [Stable p] {f} {e : EqKer N K k G} (hf : IsEqFund X f)
    (he : (eqSite N k G X S).IsCocycle (dimX K N - 1) e) (sph : OrientedSphereDiagram.IsSphKer X S e) : IsSphZeta h f e := by
  intro R J _ _ _ _ W _ _ _ _ V me ι la mι cl inv ml
  have cls (j) := meanClosed_coef (me.closed j) S (cong p K N)
  have ch : (p : R) = 0 := by rw [← map_natCast ι, CharP.cast_eq_zero, map_zero]
  obtain ⟨η, s, eq⟩ := exists_cap h me he.1 sph ι mι ch cl inv ml
  have t := (sph_of_cap h me hf
    (θ := fun j => cup (dimX K N - 1) (fun r => (X.sys (coef S (cong p K N) (V.π j)) ∅).of (r.map Prod.fst)) (eqPush fun s U => ι (e s U))) s eq)
  exact (me.sourceSystemDiagram h).sph_of_co (v := 𝟭 J) (η := fun x => eqZetaCo X S f (fun s U => ι (e s U)) la (X.sys (coef S (cong p K N) (V.π x.j)) ∅).of)
    (Z := (me.layerChainDiagram h ∅ (.inl rfl)).cx) t _ (fun _ => map_add _) fun j s _ a m => (h.isCo_eqZeta ch hf (EquivariantOperator.map_eqSite he ι) cl).desc_of m

end ArtinAllFields.SphereSpectrum.ZetaOperator₂
