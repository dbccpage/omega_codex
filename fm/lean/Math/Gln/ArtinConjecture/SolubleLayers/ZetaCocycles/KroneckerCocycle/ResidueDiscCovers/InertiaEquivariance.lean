import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.DenseFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Inertia
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}
namespace TowerGerms
open CMTypeData.TowerAvatar ArtinSoluble.C.Rec.Disc
variable {F : (n → Af k) → ℂ_[p]}

theorem germ_conj (g : Inertia p) : Germ X F → Germ X fun y => g.s (F y) := fun ⟨U, t, z, l⟩ => by
  obtain ⟨F', l, e⟩ := t.exists_extension l
  obtain ⟨F'', l, e'⟩ := t.exists_conj (F := F') ⟨limit_mono l Set.inter_subset_left fun _ _ => rfl, by simp⟩ g.s g.norm (a := 0) (b := 0)
    fun x h => by simpa using g.near h
  exact ⟨U, t, z, limit_mono l Set.inter_subset_left fun x m => (e' x m).trans (congrArg _ (e m).symm)⟩

variable {g : Inertia p} {t : 𝔾.G → 𝔾.G}

theorem acts (A : g.Acts 𝔾.D t) : g.Acts (𝔾.ProductDisc n) (t ∘ ·) := fun _ _ => A _ _

theorem ev_conj (h : IsEv X ev) (A : g.Acts 𝔾.D t) : IsEv X (𝔾 := 𝔾) fun n _ F x => g.s.symm (ev n (fun y => g.s (F y)) (t ∘ x)) where
  mem m := (acts A).hol (h.mem (germ_conj g m))
  const c := by simp [h.const]
  add a b := by have := h.add (germ_conj g a) (germ_conj g b); simp only [Pi.add_def, map_add] at this ⊢; simp [this]
  mul a b := by have := h.mul (germ_conj g a) (germ_conj g b); simp only [Pi.mul_def, map_mul] at this ⊢; simp [this]
  bound m u z b x := (g.norm_symm _).trans_le (h.bound (germ_conj g m) u z (fun y m => (g.norm _).trans_le (b y m)) _)
  comap m M x := congrArg _ <| (h.comap (germ_conj g m) M _).trans <| congrArg _ <| funext fun i => Eq.symm <|
    (map_sum (AddMonoidHom.mk' t fun x y => Inertia.Acts.comm (D := 𝔾.D.prod 𝔾.D) (t := Prod.map t t)
      (fun x => Sum.rec (A x.1) (A x.2)) A 𝔾.add_mor (x, y)) _ _).trans (Finset.sum_congr rfl fun _ _ => A.comm A (𝔾.smul_mor _) _)

theorem ev_fix (h : IsUnif X Y ev) (A : g.Acts 𝔾.D t) {U} (u : X.IsTube U) (z : 0 ∈ U) (m : F ∈ X.sec (Witt p) U) (x) :
    g.s.symm (ev n F (t ∘ x)) = ev n F x := by
  classical
  obtain ⟨a, e⟩ := exists_scalar h (ev_conj h.1 A)
  have K {U F} (u : X.IsTube U) (z : 0 ∈ U) (m : F ∈ X.sec (Witt p) U) (x) : g.s.symm (ev n F (t ∘ x)) = ev n F (a • x) :=
    have i := germ_sec u z m
    (congrArg _ (eq_of_norm_sub_le_zero (hom_sub h.1 ⟨_, i⟩ ⟨_, germ_conj g i⟩ ⟨U, u, z, fun y j => by simp [g.fix _ (m.2 y j)]⟩ _))).trans (e i x)
  refine (K u z m x).trans (congrArg _ ((acts A).eq_id (ψ := (a • ·)) (fun _ => (𝔾.smul_mor a).comp (mor_at _) _) (fun f m ρ l ε ε0 => ?_) x).symm)
  obtain ⟨_, ⟨l, G, rfl⟩, c⟩ := onto h m ρ l ε ε0
  refine ⟨_, ⟨mem_hol (l.e_int h.1 G), ?_⟩, c⟩
  obtain ⟨c, z, d⟩ := ResidueDiscFormalGroup.At.ex G.2
  have T := l.level.tors
  have r : Reg X _ _ := ⟨_, T, d.isFn.isReg⟩
  have u : X.IsTube _ := ⟨_, T, c, rfl⟩
  rw [← zero_tube T] at z
  obtain ⟨W, w, δ, δ1, b⟩ := u.exists_teich ⟨(r.alg_ex T Set.inter_subset_left).limit, by simp⟩ fun x m =>
    let ⟨y, i, q⟩ := (r.ev T m.1).exists; (congrArg norm q).trans_le (d.isFn.norm_le i)
  have b : ∀ x, ‖l.e h.1 G x - ev n (W 0) x‖ ≤ δ := hom_sub h.1 (l.hom G) ⟨_, germ_sec u z (w 0).1⟩ ⟨_, u, z, fun x m => b x (et_core m)⟩
  exact ⟨δ, δ1, fun x => by simpa [K u z (w 0).1] using C.Rec.Ser.sub_le' ((g.norm_symm _).trans_le (b (t ∘ x))) (b (a • x))⟩

variable {X' X'' : CMTypeData k p}

theorem same_trans (s : X.Same X') (t : X.Same X'') : X'.Same X'' :=
  ⟨t.j.trans s.j.symm, t.conn.trans s.conn.symm, t.mixed.trans s.mixed.symm, fun n _ U => (t.tube n U).trans (s.tube n U).symm,
    fun n _ U R u => (t.sec n U R ((s.tube n U).1 u)).trans (s.sec n U R ((s.tube n U).1 u)).symm⟩

theorem same_symm (s : X.Same X') : X'.Same X := same_trans s ⟨rfl, rfl, rfl, fun _ _ _ => .rfl, fun _ _ _ _ _ => rfl⟩

theorem germ_same (s : X.Same X') : Germ X F → Germ X' F := fun ⟨U, t, z, l⟩ => by
  classical
  obtain ⟨F', l, e⟩ := t.exists_extension l
  have : F' ∈ X'.sec ⊤ U := (s.sec n U ⊤ t).ge ⟨limit_mono l Set.inter_subset_left fun _ _ => rfl, by simp⟩
  exact ⟨U, (s.tube n U).2 t, z, limit_mono this.1 et_core (s.conn ▸ e.symm)⟩

theorem ev_same (s : X.Same X') (h : IsEv X' ev) : IsEv X ev where
  mem m := h.mem (germ_same s m)
  const := h.const
  add a b := h.add (germ_same s a) (germ_same s b)
  mul a b := h.mul (germ_same s a) (germ_same s b)
  bound m u z b := h.bound (germ_same s m) ((s.tube _ _).2 u) z (by rwa [s.conn])
  comap m := h.comap (germ_same s m)

theorem stalk_same (s : X.Same X') (R) (Z : Set (n → Af k)) : X'.stalk R Z = X.stalk R Z :=
  Set.ext fun F => exists_congr fun U => by rw [s.tube]; exact and_congr_right fun u => by rw [s.sec n U R u]

theorem ev_core (h : IsUnif X Y ev) {U} (u : X.IsTube U) (z : 0 ∈ U) (m : F ∈ X.sec ⊤ U) {a} (c : a ∈ zeroAt X.connᶜ) (i : a ∈ zeroAt X.mixed) :
    ev n F (a · • Y.v) = F a := by
  classical
  obtain ⟨F', l, e⟩ := u.exists_extension (F := F) (limit_mono m.1 et_core fun _ _ => rfl)
  refine (hom_val h ⟨F, germ_sec u z m⟩ u z l e ⟨a, c⟩).trans ?_
  simpa [add_neg_eq_zero] using u.norm_le ⟨0, z⟩ ((limit_mono (F' := F') l Set.inter_subset_left fun _ _ => rfl).add
    ((u.const_mem (R := ⊤) (c := -1) trivial).1.mul m.1)) et_core (r := 0) (fun x m => by simp [e m]) a ⟨zero_add a ▸ u.add_mem z c, i⟩

theorem change_idele {ev' : AuxiliaryCoverData 𝔾} (h : IsUnif X Y ev) (u : (Af k)ˣ) (one : ∀ w ∉ X.conn, Ad.ev w u.val = 1) (h' : IsEv { X with b := X.b * u } ev')
    (e : ∀ {n : Type} [Fintype n] {F}, Germ X F → ∀ x, ev' n F x = ev n F (u.val • x)) : IsUnif { X with b := X.b * u } Y ev' := by
  classical
  let X' : CMTypeData k p := { X with b := X.b * u }
  have Fl {n : Type} [Fintype n] (x : n → Af k) : fl X' x = fl X (u.val • x) := by
    rw [fl, (Homeomorph.smul u).nhds_eq_comap x, comap_comap]
    refine congrArg (comap · _) (funext₂ fun y i => ?_)
    change u.val * ((X.b * u)⁻¹.val * _) = X.b⁻¹.val * _
    simp [mul_assoc]
  have Ex {n : Type} [Fintype n] (f) (x : n → Af k) : X'.extend f x = X.extend f (u.val • x) := congrArg (limUnder · f) (Fl x)
  have St {n : Type} [Fintype n] {U : Set (n → Af k)} (t : X.IsTube U) (x) : u.val • x ∈ U ↔ x ∈ U := by
    have : u.val • x - x ∈ zeroAt X.connᶜ := fun i w m => show Ad.ev w (u.val * x i - x i) = 0 by simp [one w m]
    exact ⟨fun m => by simpa using t.add_mem m (neg_zeroAt this), fun m => by simpa using t.add_mem m this⟩
  have Tb {n : Type} [Fintype n] {L} (t : tors L = X.M n) (c : Chart X.ι L) : X'.tube (n := n) c = X.tube c := Set.ext fun x => by
    refine (mem_tube_iff_frequently (X := X')).trans ?_
    rw [← St ⟨_, t, c, rfl⟩, mem_tube_iff_frequently, Fl]; rfl
  have K {n : Type} [Fintype n] {F F'} (g : Germ X F') (i : ∀ y, F y = F' (u.val • y)) (x) : ev' n F x = ev n F' (u.val • x) := by
    have E (y) (m : y ∈ zeroAt X.conn) : F y = F' y := (i y).trans <| congrArg _ <| funext fun i => Ad.ev_ext fun w => by
      by_cases c : w ∈ X.conn
      · simp [show Ad.ev w (y i) = 0 from m i w c]
      · simp [one w c]
    have ⟨U, t, z, l⟩ := g
    have g' : Germ X F := ⟨U, t, z, limit_mono l le_rfl fun y m => (E y m.2).symm⟩
    exact (e g' x).trans (eq_of_norm_sub_le_zero (hom_sub h.1 ⟨_, g'⟩ ⟨_, g⟩ ⟨U, t, z, fun y m => by simp [E y m.2]⟩ _))
  refine ⟨h', fun {n _ F U} ⟨L, t, c, q⟩ z l a x => ?_, fun {n _ L G} t c z reg r P O => ?_⟩
  · have t : X.IsTube U := ⟨L, t, c, q.trans (Tb t c)⟩
    have l : X.IsLimit U fun y => F (u⁻¹.val • y) := fun ε ε0 => by
      obtain ⟨L, t', c, G, r, s, b⟩ := l ε ε0
      refine ⟨L, t', c, G, r, s.trans (Tb t' c).le, fun y m => ?_⟩
      have i : u.val • u⁻¹.val • y = y := by simp [smul_smul]
      have := b (u⁻¹.val • y) (by rwa [← St t, i])
      rwa [Ex, i] at this
    let b : Tor X n := u.val • ⟨a.1, a.2⟩
    have g := germ_of (t.translate b.1) (t.add_mem z b.2) (l.translate b.1)
    simp only [add_comm _ b.1] at g
    rw [K g (by simp [b, smul_smul]), K (germ_of t z l) (by simp [smul_smul]), smul_add]
    exact (h.shift t z l b _).trans (congrArg _ (congrArg (· + _) (funext fun _ => mul_smul _ _ _)))
  have T : Tendsto (u.val • ·) (𝔾.nhd n) (𝔾.nhd n) := by
    have R : (𝔾.ProductDisc n).rad 0 = 0 := (frame n Y).rad_zero
    have Z (i) := norm_le_zero_iff.1 ((ReciprocityFractions.le_rad 0 i).trans R.le)
    have : Tendsto (fun x => (𝔾.ProductDisc n).rad (0 + u.val • x)) (𝔾.nhd n) (𝓝 ((𝔾.ProductDisc n).rad (0 + u.val • 0))) :=
      (tendsto_pi_nhds.2 fun i => tendsto_of_T (mor_aff 0 u.val i 1) (x := id) (y := 0) fun i b => by
        obtain rfl | b0 := eq_or_ne b 0
        · simpa using tendsto_const_nhds
        have b0 := Real.zero_rpow (show ((b : ℚ) : ℝ) ≠ 0 by simpa using b0)
        rw [show (𝔾.ProductDisc n).T 0 i b = 0 by rw [← norm_eq_zero, C.Rec.norm_addChar, Z, norm_zero, b0]]
        exact squeeze_zero_norm (fun x => (C.Rec.norm_addChar _ _).trans_le (Real.rpow_le_rpow (norm_nonneg _) (ReciprocityFractions.le_rad x i) (C.Rec.Ser.exponent_nonneg₂ b)))
          ((tendsto_comap.rpow_const (.inr (C.Rec.Ser.exponent_nonneg₂ b))).trans_eq (congrArg _ b0))).norm
    simp only [zero_add, smul_zero, R] at this
    exact tendsto_comap_iff.2 this
  refine (((h.taylor t c z reg r P O).comp_tendsto T).congr_left fun x => congrArg₂ (· - ·)
    (K (germ_of ⟨_, t, c, rfl⟩ ((zero_tube (X := X) t).2 z) (Reg.isNat (X := X) ⟨_, t, reg⟩ t).self.limit) (Ex _) x).symm
      (congrArg (MvPolynomial.eval₂ X.ι · P) (funext fun a => ?_))).trans (.pow (.of_bound ‖fun i => padicEmb X.ι (X.ord n i).2.1 u.val‖ (.of_forall fun x => ?_)) r)
  · obtain ⟨j, -, -, -, b : ∀ x, _ = j (Ad.ev _ x)⟩ := padicEmb_spec (existsUnique_induces X.ι a.2.1).exists.choose_spec
    change _ * Y.q _ (u.val • x a.1) = -(padicEmb X.ι a.2.1 (X.b.val * u.val) / X.Ω a.2) * Y.q a.2 (x a.1)
    simp only [Y.q_smul, b, map_mul]; ring
  rw [norm_norm, norm_norm]
  exact le_of_eq_of_le (congrArg _ (funext fun _ => Y.q_smul _ _ _)) (_root_.norm_mul_le _ _)

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
