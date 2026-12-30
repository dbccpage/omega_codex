import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Suspension
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
open CategoryTheory Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.CarrierData
open Ch
open ArtinSoluble.Z.K hiding ExactAt cob
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {k G G' W W' M M' N N' : Type} [CommRing k] [Group G] [Group G']
  [AddCommGroup M] [Mean p M] [Module (ZMod p) M] [AddCommGroup N] [Mean p N] [Module (ZMod p) N]
  [AddCommGroup M'] [Mean p M'] [Module (ZMod p) M'] [AddCommGroup N'] [Mean p N'] [Module (ZMod p) N'] [Module k M] [Module k N]

def Means.Lifts {X : CarrierData k G W M N} (h : X.Means p) (f : Prop) (L : Pic p G) (n : ℕ) (c : List (G × W) → M → N) : Prop :=
  ∃ g, h.Rel f (-n) g (homog (-n) c) ∧ Sph (𝟭 _) (h.fam f).lift (OrientedSphereDiagram.comap (LabelSetObject.pr X.act) L • h.tgt.lift) (-n) g

structure IsSph (X : CarrierData k G W M N) (L : Pic p G) (n : ℕ) (c : List (G × W) → M → N) : Prop where
  means : X.Means p
  tot : X.Tot ⊤ c
  closed : cob c = 0
  lifts : means.Lifts False L n c

variable {X : CarrierData k G W M N} {L : Pic p G} {n : ℕ} {c : List (G × W) → M → N}

theorem homog_neg {V M : Type} (n : ℕ) (c : List V → M → N) (s m) : homog (-n) c s m = if s.length = n + 1 then c s m else 0 :=
  if_congr (by omega) rfl rfl

theorem Means.lifts_iff {h : X.Means p} {f} : h.Lifts f L n c ↔ ∃ z, (h.fam f).Spherical h.tgt (OrientedSphereDiagram.comap (LabelSetObject.pr X.act) L) n z ∧
    ∀ j s, s.length = n + 1 → lab s ⊆ j.S → ∀ m, (z j s m).1 = c s m := by
  refine ⟨fun ⟨g, r, s⟩ => ⟨fun j s m => g j ((h.fam f).of j s m), .of_sph s fun _ _ _ _ _ => rfl, fun j s e l m => ?_⟩,
    fun ⟨z, s, e⟩ => ⟨_, ⟨s.isNat, fun j t l m => ?_⟩, s.sph⟩⟩
  · rw [r.eq j s l, homog_neg, if_pos e]
  · rw [s.ev_of (h.mem_sub_of_labels_subset l m), homog_neg]
    split_ifs with k
    exacts [e j t k l m, rfl]

theorem IsSph.sub_cob {b} (h : X.IsSph L n c) (t : X.Tot ⊤ b) : X.IsSph L n (c - cob b) := by
  obtain ⟨g, r, s⟩ := h.lifts
  obtain ⟨g', r'⟩ := h.means.exists_nat (f := False) (·.elim) t.d (-n)
  refine ⟨h.means, h.tot.sub t.d, by simp [cob_sub', h.closed], _, ?_, s.sub ((r'.null_iff (·.elim)).2 ⟨_, t.homog _, (cob_homog _ _).symm⟩).sph⟩
  rw [show homog (-n) (c - cob b) = homog (-n) c - homog (-n) (cob b) by ext; simp only [homog, Pi.sub_apply]; split_ifs <;> simp]
  exact r.sub r'

section
variable [Module k M'] [Module k N'] {Y : CarrierData k G' W' M' N'} {q : G' →* G} {π : W' → W} {a : M' →+ M} {b : N →+ N'}

abbrev Hom.functor (φ : X.Hom Y q π a b) : LabelSetObject Y.act ⥤ LabelSetObject X.act where
  obj j := ⟨π '' j.S⟩
  map γ := ⟨q γ.1, by rintro _ ⟨w, m, rfl⟩; exact ⟨_, γ.2 m, φ.act _ _⟩⟩
  map_id _ := Subtype.ext q.map_one
  map_comp _ _ := Subtype.ext (q.map_mul _ _)

theorem homog_pull (q : G' → G) (e) : homog e (pull q π a b c) = pull q π a b (homog e c) := by ext; simp [homog, pull_apply, apply_ite b]

theorem Hom.exists_sph (φ : X.Hom Y q π a b) (h : X.Means p) (h' : Y.Means p) (f : Prop) (L : Pic p G) (ma : IsMean p a)
    (mb : ∀ v : Fin p → N, (∀ i, v i ∈ X.car (.range π)) → b (mean v) = mean fun i => b (v i)) :
    ∃ A C, Sph φ.functor (h'.fam False).lift (h.fam f).lift 0 A ∧
      Sph (𝟭 _) ((OrientedSphereDiagram.comap (LabelSetObject.pr X.act) L • h.tgt.lift).comap φ.functor) (OrientedSphereDiagram.comap (LabelSetObject.pr Y.act) (Pic.comap q L) • h'.tgt.lift) 0 C ∧
      ∀ {e g c}, h.Rel f e g c → h'.Rel False e (fun j x => C j (g _ (A j x))) (pull q π a b c) := by
  have A : (h'.fam False).Hom (h.fam f) φ.functor (Prod.map q π) fun _ _ => a := .strict _ (fun γ x => Prod.ext (q.map_mul _ _) (φ.act _ _))
    (fun j s _ _ => allIf_map a fun l => by rw [labels_map_prodMap]; exact Set.image_mono l) (fun _ _ _ _ _ => allIf_map a (·.1.elim))
    (fun _ => a.map_add) (fun γ => φ.ρ γ.1) fun _ => ma
  have up (j : LabelSetObject Y.act) := X.mono (Set.image_subset_range π j.S)
  have C := (h.tgt.comap φ.functor).sph h'.tgt (𝟭 _) (fun j y => ⟨b y, φ.car _ _ y.2⟩) (fun _ _ _ => Subtype.ext (b.map_add _ _))
    (fun γ y => Subtype.ext (φ.σ γ.1 _ (up _ y.2))) fun j v => Subtype.ext (mb _ fun i => up _ (v i).2)
  refine ⟨_, fun j y => ⟨b y.1, φ.car _ _ y.2⟩, A.sph, ?_, fun {e g c} r => ⟨?_, fun j s l m => ?_⟩⟩
  · rw [StableData.Lift.comap_smul, MeanDiagram.comap_lift, ← OrientedSphereDiagram.comap_comp, ← OrientedSphereDiagram.comap_comp]
    exact C.twist' _
  · exact (isNat_comap.2 (A.isMap.toIsNat.comp r.isNat (n := e))).comp C.isMap.toIsNat
  · exact congrArg b ((congrArg (fun x => (g _ x).1) (A.chainMap_of₂ (h'.mem_sub_of_labels_subset l m))).trans (r.eq _ _ (by rw [labels_map_prodMap]; exact Set.image_mono l) _))

theorem IsSph.pull (s : X.IsSph L n c) (φ : X.Hom Y q π a b) (h' : Y.Means p) (ma : IsMean p a)
    (mb : ∀ v : Fin p → N, (∀ i, v i ∈ X.car (.range π)) → b (mean v) = mean fun i => b (v i)) : Y.IsSph (Pic.comap q L) n (pull q π a b c) := by
  obtain ⟨A, C, sA, sC, k⟩ := φ.exists_sph s.means h' False L ma mb
  obtain ⟨g, r, sg⟩ := s.lifts
  exact ⟨h', φ.tot s.tot, by rw [cob_pull, s.closed, map_zero], _, by rw [homog_pull]; exact k r, ((sg.comap φ.functor).pre (sph_comap_iff.2 sA) (n := -n)).post sC⟩

theorem IsCarriedQuasiIso.lifts {Y : CarrierData k G W' M' N} (φ : X.IsCarriedQuasiIso Y π a) (h : X.Means p) {f : Prop} (hf : f → ∀ S ≠ .univ, X.car S = ⊥) (ma : IsMean p a)
    (t : X.Tot ⊤ c) (cl : cob c = 0) (s : Y.IsSph L n (pull id π a (.id N) c)) : h.Lifts f L n c := by
  obtain ⟨A, C, sA, sC, k⟩ := φ.exists_sph h s.means f L ma fun _ _ => rfl
  rw [Pic.comap_id] at sC
  obtain ⟨g, r⟩ := h.exists_nat hf t (-n)
  obtain ⟨g', r', sg⟩ := s.lifts
  refine ⟨g, r, (Stable.kan _ _).rigid (h.free f) (s.means.free False) sA (StableData.Lift.sph_comap _ _) sC (fun e _ u m => ?_) (fun e _ u m nu => ?_)
    (r.isMap_iff.2 (homog_closed _ cl)) (sg.congr fun j x => ?_)⟩
  · obtain ⟨y, ry⟩ := Means.exists_co m.toIsNat
    obtain ⟨z, b, tz, cz, tb, eq⟩ := φ.surj y ry.tot (ry.isMap_iff.1 m)
    obtain ⟨v, rv⟩ := h.exists_nat hf tz e
    refine ⟨v, rv.isMap_iff.2 (homog_closed _ cz), ((ry.sub (k rv)).null_iff (·.elim)).2 ⟨_, tb.homog (e + 1), ?_⟩⟩
    rw [cob_homog, ← ry.homog, ← homog_pull, MonoidHom.coe_id, eq]
    ext; simp only [homog, Pi.sub_apply]; split_ifs <;> simp
  · obtain ⟨z, rz⟩ := Means.exists_co m.toIsNat
    obtain ⟨b, tb, eq⟩ := ((k rz).null_iff (·.elim)).1 nu
    exact (rz.null_iff hf).2 (φ.inj z b rz.tot (rz.isMap_iff.1 m) tb eq)
  · induction x using s.means.ind with
    | add x y a b => exact ((r'.add j x y).trans (congrArg₂ (· + ·) a b)).trans ((k r).add j x y).symm
    | of s l m => exact Subtype.ext (((r'.eq j s l m).trans (by rw [homog_pull]; rfl)).trans ((k r).eq j s l m).symm)

theorem IsCarriedQuasiIso.sph {Y : CarrierData k G W' M' N} (φ : X.IsCarriedQuasiIso Y π a) (h : X.Means p) (ma : IsMean p a)
    (t : X.Tot ⊤ c) (cl : cob c = 0) (s : Y.IsSph L n (pull id π a (.id N) c)) : X.IsSph L n c := ⟨h, t, cl, φ.lifts h (·.elim) ma t cl s⟩

theorem IsSph.extend {Y : CarrierData k G W' M' N} {y} (s : Y.IsSph L n y) (h : X.Means p) (φ : X.Hom Y (.id G) π a (.id N)) (ma : IsMean p a)
    (iπ : Function.Injective π) (ia : Function.Injective a) (car : ∀ S : Set W', S.Nonempty → Y.car S ≤ X.car (π '' S)) (A : Subgroup G) [A.Normal]
    (ex : X.Stab A (reach π a.range) → X.IsRelativelyExact A (reach π a.range) ⊤) : ∃ z, X.IsSph L n z ∧ ∀ s m, z (List.map (Prod.map id π) s) (a m) = y s m := by
  obtain ⟨q, e⟩ := φ.quasiIso_restriction_of_injective p iπ ia car ex
  obtain ⟨z, t, cl, rfl⟩ := e y s.tot s.closed
  exact ⟨z, q.sph h ma t cl s, fun _ _ => rfl⟩
end

theorem IsSph.tensor {k' A : Type} [CommRing k'] [Module k' M'] [Module k' N'] [AddCommGroup A] [Mean p A] [Module (ZMod p) A]
    (s : X.IsSph L n c) {Y : CarrierData k' G W M' N'} (h : Y.Means p) (act : Y.act = X.act) (T : MeanDiagram p fun _ : SingleObj G => A)
    (μ : A →ₗ[ZMod p] M →ₗ[ZMod p] M') (ν : A →ₗ[ZMod p] N →ₗ[ZMod p] N') (te : IsTensorProduct μ)
    (mμ : IsMean₂ p fun a b => μ a b) (mν : IsMean₂ p fun a b => ν a b)
    (nμ : ∀ (γ : G) a b, Y.ρ γ (μ a b) = μ (T.map (i := .star G) (j := .star G) γ a) (X.ρ γ b))
    (nν : ∀ (γ : G) a b, Y.σ γ (ν a b) = ν (T.map (i := .star G) (j := .star G) γ a) (X.σ γ b))
    (car : ∀ S a, ∀ b ∈ X.car S, ν a b ∈ Y.car S) : ∃ z, Y.IsSph L n z ∧ ∀ s a b, z s (μ a b) = ν a (c s b) := by
  obtain ⟨z, ez⟩ : ∃ z : List (G × W) → M' →ₗ[ZMod p] N', ∀ s a b, z s (μ a b) = ν a (c s b) :=
    ⟨fun l => te.lift (ν.compl₂ ((s.tot.hom l).toZModLinearMap p)), fun _ => te.lift_eq _⟩
  have mv : Y.mv = X.mv := by unfold mv; rw [act]
  refine ⟨fun s => z s, ⟨h, ⟨fun m => ?_, by simp, fun l m => ?_, fun γ _ l m => ?_⟩, funext₂ fun l m => ?_, ?_⟩, ez⟩
  · exact te.inductionOn m (by simp [ez, s.tot.nil]) (by simp +contextual)
  · exact te.inductionOn m (fun a b => ez l a b ▸ car _ _ _ (s.tot.mem l b)) (by simp +contextual [add_mem])
  · exact te.inductionOn m (by simp [nμ, nν, ez, mv, s.tot.inv]) (by simp +contextual)
  · rw [cob_apply]
    refine te.inductionOn m (fun a b => ?_) (by simp +contextual [cob_add])
    simp only [ez]; rw [← map_cob, ← cob_apply, s.closed]; exact map_zero _
  obtain ⟨_, ρ, σ, C, mm⟩ := Y
  obtain rfl : _ = X.act := act
  obtain ⟨y, sy, ey⟩ := Means.lifts_iff.1 s.lifts
  let U := T.comap (LabelSetObject.pr X.act)
  have pr : (h.fam False).IsProd (.bar (.triv _ Unit) U) (s.means.fam False) (fun _ => ()) id fun _ => μ := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun φ => nμ φ.1, fun _ => mμ, fun j l _ => ?_⟩
    refine .of_injective te.1 (fun a _ _ => allIf_map (μ a).toAddMonoidHom (by simp)) (fun m k => ?_) (.inl (if_neg (·.1)))
    obtain k | rfl := mem_allIf.1 k
    exacts [te.inductionOn m (fun a b => AddSubgroup.subset_closure ⟨a, trivial, b, s.means.mem_sub_of_labels_subset (by simpa using k) _, rfl⟩) fun _ _ => add_mem, zero_mem _]
  obtain ⟨w, sw, ew⟩ := pr.exists_cup (U := h.tgt) (Fam.spherical_of_sph (L := 1) (Y := U) (g := fun _ x => x) _ (by rw [one_smul]; exact sph_id _)) sy
    (fun j => .mk₂ _ (fun a b => ⟨ν a b, car _ _ _ b.2⟩) (fun _ _ _ => Subtype.ext (ν.map_add₂ _ _ _)) (fun _ _ _ => Subtype.ext (ν.map_smul₂ _ _ _))
      (fun _ _ _ => Subtype.ext ((ν _).map_add _ _)) fun _ _ _ => Subtype.ext ((ν _).map_smul _ _)) (fun φ _ _ => Subtype.ext (nν φ.1 _ _)) fun _ _ _ => Subtype.ext (mν _ _)
  rw [one_mul, zero_add] at sw
  refine Means.lifts_iff.2 ⟨w, sw, fun j t e l m => ?_⟩
  let φ : M' →+ N' := .mk' (fun m => (w j t m).1) fun x y => congrArg Subtype.val (sw.add j t e x (h.mem_sub_of_labels_subset l _) y (h.mem_sub_of_labels_subset l _))
  change φ m = _
  refine te.inductionOn m (fun a b => (congrArg Subtype.val (ew j t (by omega) a trivial b (s.means.mem_sub_of_labels_subset (by simpa using l) _))).trans ?_) (by simp +contextual)
  rw [ez, ← ey j t e l, List.map_id]; rfl

abbrev Means.Plain (h : X.Means p) (L : Pic p G) (n : ℕ) (c : List G → M → N) : Prop :=
  (Fam.bar (.smul G G) (.ofRep X.ρ h.ρ)).Spherical (.ofRep X.σ h.σ) L n fun _ => c

theorem Means.of_plain (h : X.Means p) (top : ∀ S y, y ∈ X.car S) {c} (s : h.Plain L n c) : X.IsSph L n (homog (-n) fun s => c (s.map Prod.fst)) := by
  have := (s.pull (E := h.fam False) (w := LabelSetObject.pr X.act) (π := Prod.fst) (.strict (fun _ m => m) (fun _ _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ k => (mem_allIf.1 k).resolve_left (·.1)) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id)).map (Y := h.tgt)
    (fun _ y => ⟨y, top _ y⟩) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨g, r, sg⟩ := (lifts_iff (c := fun s => c (s.map Prod.fst))).2 ⟨_, this, fun _ _ _ _ _ => rfl⟩
  exact ⟨h, r.tot, r.isMap_iff.1 sg.isMap, lifts_iff.2 ⟨_, this, fun _ _ e _ _ => by rw [homog_neg, if_pos e]⟩⟩

theorem Means.Lifts.top {h : X.Means p} {f} (s : h.Lifts f L n c) : ((h.fam f).comap (LabelSetObject.top _)).Spherical (.ofRep X.σ h.σ) L n fun _ => c := by
  obtain ⟨z, s, e⟩ := lifts_iff.1 s
  have := (s.pull (Fam.hom_comap _ (LabelSetObject.top _))).map (Y := .ofRep X.σ h.σ) (fun _ y => y.1) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  rw [← OrientedSphereDiagram.comap_comp, show OrientedSphereDiagram.comap (LabelSetObject.top X.act ⋙ LabelSetObject.pr X.act) L = L from OrientedSphereDiagram.comap_id L] at this
  exact this.congr fun j s l m _ => by rw [List.map_id]; exact e _ s l (Set.subset_univ _) m

theorem IsSph.plain {X : CarrierData k G Unit M N} {c} (s : X.IsSph L n c) : s.means.Plain L n fun l => c (l.map (·, ())) :=
  s.lifts.top.pull' (π := (·, ())) (.strict (fun _ m => m) (fun _ _ => rfl) (fun _ _ _ _ _ => mem_allIf.2 (.inl (Set.subset_univ _)))
    (fun _ _ _ _ _ k => mem_allIf.2 (.inr k)) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id)

theorem IsSph.prism {X : CarrierData k G Bool M N} {c} (s : X.IsSph L (n + 1) c) (act : X.act = 1) (z : ∀ S ≠ .univ, X.car S = ⊥) :
    s.means.Plain L n fun l m => prism (·, false) (·, true) (c · m) l := by
  have e (c : List (G × Bool) → M → N) : EisensteinKronecker₂.pull id id (AddMonoidHom.id M) (.id N) c = c := by ext; simp [pull_apply]
  have q : X.IsCarriedQuasiIso X id (.id M) := ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by simp⟩,
    fun y t cl => ⟨y, 0, t, cl, .zero, by rw [e]; simp⟩, fun z b _ _ t k => ⟨b, t, e z ▸ k⟩⟩
  refine spherical_prism (q.lifts (L := L) (n := n + 1) s.means (f := True) (fun _ => z) .id s.tot s.closed (by rwa [e])).top (.smul G G)
    (fun γ x y => Prod.ext rfl (congrArg (· γ y) act).symm) (fun _ _ _ => mem_allIf.2 (.inl (Set.subset_univ _)))
    fun _ l _ b k => mem_allIf.2 (.inl ⟨trivial, fun u => ?_⟩)
  simpa using (labels_subset_iff (S := {b})).2 k (Set.eq_univ_iff_forall.1 u !b)

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂.CarrierData
