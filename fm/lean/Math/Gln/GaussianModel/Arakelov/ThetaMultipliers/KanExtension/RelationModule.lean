import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.GradedBimodule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open CategoryTheory GaussianVarieties MulOpposite Finset Matrix Pres Filter
open GaussianVarieties.Jets (Scale Idx Cx kos)
open GaussianVarieties.Heart (Toric toric)

section
variable {A σ I M ι κ μ : Type} [Ring A] [Fintype σ] [LinearOrder σ] [AddCommGroup M] {s : Scale A σ} {c k : ℕ} {b : ℤ} [Fintype ι] [Fintype κ]

@[simps deg] def Right.prod (S : I → Right s M) : Right s (I → M) where
  act :=
    { toFun t := .pi fun i => (S i).act t ∘ₗ .proj i
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
  deg g := .pi .univ (S · |>.deg g)
  mem h k i t := (S i).mem h (k i t)

@[simp] theorem Right.prod_act (S : I → Right s M) (t v i) : (Right.prod S).act t v i = (S i).act t (v i) := rfl

variable {S : I → Right s M}

theorem exact_prod {m : Matrix ι κ A} {n : Matrix κ μ A} {a b} (h : ∀ i, (S i).Exact m n a b) : (Right.prod S).Exact m n a b := fun z u e => by
  choose y p q using fun i => h i (z · i) (u · i trivial) (funext fun j => by simpa [Right.mat_apply] using congr($e j i))
  exact ⟨fun j i => y i j, fun j i _ => p i j, funext₂ fun j i => by simpa [Right.mat_apply] using congr($(q i) j)⟩

theorem fine_prod {T : Ray s c} (h : ∀ i, (S i).Fine k b T) : (Right.prod S).Fine k b T :=
  ⟨fun g l => (Right.sound_iff _).2 (exact_prod fun i => (Right.sound_iff _).1 ((h i).reg g l)), fun q p g l => exact_prod fun i => (h i).exact q p g l⟩

variable (s c b) in
inductive Long : ∀ {U V : Idx}, ℤ → ℤ → Matrix U V A → Prop
  | mk : ∀ {tw} (K : Cx s tw), Local c K → (∀ p, b ≤ tw (p + 1)) → Long (tw 1) (tw 0) (K.d 0)

theorem Long.next {U V W : Idx} {a a' e} {f : Matrix U V A} {g : Matrix V W A} (h : Long s c b a a' f) (k : s.Splits c a a' e f g) (l : b ≤ a') :
    Long s c b a' e g ∧ ∀ (S : Right s M) (d : ℤ), Reg S.axial (d + b) → S.Exact f g (fun _ => d + a) fun _ => d + a' := by
  obtain ⟨K, p, q⟩ := h
  exact ⟨.mk _ (p.cons k) (Nat.rec l fun n _ => q n), fun S d reg => Right.exact_of_local_of_reg (p.cons k) reg (by rintro (_ | n) - <;> simp [*])⟩

theorem exists_cycles {S : Right s M} {T : Ray s c} (h : S.Fine k (b - Fintype.card σ) T) : ∃ (C : Right s (Finset σ → M)) (d : C.Hom C (kos (S.axial.axis · ^ 1))),
    (∀ t v U, C.act t v U = S.act t (v U)) ∧ (∀ g v, v ∈ C.deg g ↔ ∀ U, v U ∈ S.deg (g - Fintype.card σ + #U * (1 : ℕ))) ∧ C.Fine k b T ∧ d.ker.Fine k b T := by
  let C := Right.prod (s := s) fun U : Finset σ => ⟨S.act, fun g => S.deg (g - Fintype.card σ + #U * (1 : ℕ)), fun p => S.mem (by simpa using p)⟩
  have d : C.Hom C (kos (S.axial.axis · ^ 1)) := ⟨fun m U _ => kos_mem (P := S.axial) (m · trivial) U, fun t v => funext fun U => by
    simp only [C, Right.prod_act, Jets.kos_apply, map_sum, map_zsmul, pow_one]
    exact sum_congr rfl fun j _ => congrArg _ congr($(((s.central j t.unop).op.map S.act).eq) _)⟩
  have f : C.Fine k b T := fine_prod fun U => h.congr (e := #U - Fintype.card σ) rfl fun g _ => congrArg S.deg (by grind)
  have onto (g) (l : b ≤ g) : d.ker.deg g ≤ (C.deg g).map (kos (S.axial.axis · ^ 1)) :=
    fun z m => (h.reg _ (by omega) z (m.1 · trivial) m.2).imp fun _ h => ⟨fun U _ => h.1 U, h.2⟩
  have this (j) : ∀ q ≥ k, Fintype.card σ ≤ q + j → d.ker.Fine q b T := by
    induction j with
    | zero => exact fun q _ => Right.fine_of_reg T (reg_cycles (k := 0) (fun _ => d.axial) (fun _ => kos_sq (P := S.axial)) (fun _ _ => f.reg) fun _ _ => onto)
    | succ j ih => exact fun q _ _ => Right.Short.quot (S := C) (S₁ := d.ker) (i := .id) ⟨⟨And.left, fun _ _ => rfl⟩, ⟨fun m => ⟨d.mem m, kos_sq (P := S.axial) _⟩, d.comm⟩,
        fun _ _ _ _ => id, fun _ _ => And.right, fun _ _ v m => ⟨v, m, rfl⟩, onto⟩ (ih _ (by omega) (by omega)) f.mono
  exact ⟨C, d, fun _ _ _ => rfl, by simp [C], f, this (Fintype.card σ) k le_rfl (by simp)⟩
end

variable {G B R M μ : Type} [AddCommGroup G] [Ring B] [Ring R] [Algebra Qbar R] [AddCommGroup M] {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r}
  (c : Const R 𝒯) (e : G) (P : Pres ξ) {Q F Y : Pres ξ} {b : G} {g t : ℤ}

def relations (b : G) : AddSubgroup (P.ι → B) := (P.null fun _ : Unit => b).comap (.mk' (replicateCol Unit) fun _ _ => rfl)

variable {P}

theorem mem_relations {w} : w ∈ relations P b ↔ (∀ i, w i ∈ 𝒯.deg (b - P.src i)) ∧
    ∀ j, ∀ᶠ k : ℕ in atTop, ∃ h : P.κ → B, (∀ l, h l ∈ 𝒯.deg (b + k • ξ.unit - P.tgt l)) ∧ P.rel *ᵥ h = ξ.form j ^ k • w :=
  ⟨fun h => ⟨(h.1 · ()), fun j => (h.2 j).mono fun _ ⟨u, p, q⟩ => ⟨(u · ()), (p · ()), funext fun i => congr($q i ())⟩⟩,
    fun h => ⟨fun i _ => h.1 i, fun j => (h.2 j).mono fun _ ⟨u, p, q⟩ => ⟨replicateCol _ u, fun i _ => p i, congrArg (replicateCol _) q⟩⟩⟩

theorem null_iff [Finite μ] {b : μ → G} {m} : m ∈ P.null b ↔ ∀ l, (m · l) ∈ relations P (b l) := by
  simp only [mem_relations]
  refine ⟨fun h l => ⟨(h.1 · l), fun j => (h.2 j).mono fun _ ⟨u, p, q⟩ => ⟨(u · l), (p · l), funext fun i => congr($q i l)⟩⟩,
    fun h => ⟨fun i l => (h l).1 i, fun j => (eventually_all.2 (h · |>.2 j)).mono fun k h => ?_⟩⟩
  choose u p q using h
  exact ⟨.of fun i l => u l i, fun i l => p l i, Matrix.ext fun i l => congr($(q l) i)⟩

theorem mulVec_mem [Fintype μ] {a : μ → G} {m h} (p : m ∈ P.null a) (q : ∀ l, h l ∈ 𝒯.deg (b - a l)) : m *ᵥ h ∈ relations P b :=
  Pres.mul_mem (n := replicateCol Unit h) p fun l _ => q l

theorem relations_of_local {w} (m : ∀ i, w i ∈ 𝒯.deg (b - P.src i)) (h : ∀ j, ∃ k : ℕ, ξ.form j ^ k • w ∈ relations P (b + k • ξ.unit)) : w ∈ relations P b :=
  null_of_local (fun i _ => m i) h

variable (P)

def cols := Right.prod fun i => (along ξ c (e - P.src i)).toRight

theorem mem_cols {w} : w ∈ (cols c e P).deg g ↔ ∀ i, w i ∈ 𝒯.deg (e + g • ξ.unit - P.src i) := by simp [cols, add_sub_right_comm]

def rels : Right (toric R r) (P.ι → B) := ⟨(cols c e P).act, fun g => (relations P (e + g • ξ.unit)).toIntSubmodule, fun {a b f w} p q => by
  have := mulVec_mem (b := e + b • ξ.unit) (h := fun _ => eval ξ c.ring f) q fun _ => Graded.cast (eval_mem ξ c.mem p)
  exact Set.mem_of_eq_of_mem (by ext; simp [cols, mulVec, dotProduct]) this⟩

theorem mem_rels {w} : w ∈ (rels c e P).deg g ↔ w ∈ relations P (e + g • ξ.unit) := .rfl

theorem rels_le : (rels c e P).deg g ≤ (cols c e P).deg g := fun _ h => (mem_cols ..).2 (mem_relations.1 h).1

theorem rels_pow (j) (k : ℕ) (w) : ((rels c e P).axial.axis j ^ k) w = ξ.form j ^ k • w := by
  rw [Right.axis_pow]; ext i
  exact (congrArg (w i * ·) (by rw [unop_op, map_pow, Heart.toric_axis, eval_axis] : eval ξ c.ring (unop _) = _)).trans ((ξ.central j _).pow_left k).symm

variable {P}

def column {ι κ : Type} [Fintype κ] (m : Matrix ι κ B) := (AddMonoidHom.mk' m.mulVec m.mulVec_add).toIntLinearMap

@[simp] theorem column_apply {ι κ : Type} {_ : Fintype κ} (m : Matrix ι κ B) (v) : column m v = m *ᵥ v := rfl

theorem hom_rels (f : P ⟶ Q) : (rels c e Q).Hom (rels c e P) (column (val f)) :=
  ⟨val_mul_mem f, fun _ _ => by ext; simp [rels, cols, mulVec, dotProduct, Finset.sum_mul, mul_assoc]⟩

variable {c e} {n k : ℕ} {T : Ray (toric R r) n}

theorem onto_rels {S S' : Right (toric R r) M} {p} (h : S.Hom (rels c e P) p) (ker : Reg h.ker.axial t) (big : Reg S'.axial t) (act : S'.act = S.act)
    (le : ∀ g, S.deg g ≤ S'.deg g) (sat : ∀ (k : ℕ), ∀ v ∈ S'.deg g, (∀ j, (S.axial.axis j ^ k) v ∈ S.deg (g + k)) → v ∈ S.deg g) (reg : Reg (cols c e P).axial t)
    (gen : ∀ (g : ℤ) (u : P.κ → B), (∀ l, u l ∈ 𝒯.deg (e + g • ξ.unit - P.tgt l)) → P.rel *ᵥ u ∈ (S.deg g).map p) (l : t ≤ g) :
    (rels c e P).deg g ≤ (S.deg g).map p := fun w m => by
  obtain ⟨k, pos, o⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 (mem_relations.1 m).2)).exists
  obtain ⟨v, a, b⟩ := Reg.glue h.axial ker big (funext fun _ => by simp [act]) le pos (w := w)
    (fun j => have ⟨u, a, b⟩ := o j; (rels_pow c e P j k w).symm ▸ b ▸ gen _ u fun l => Graded.cast (a l)) l
  have s := sat k v a (b · |>.1)
  exact ⟨v, s, sub_eq_zero.1 (reg.eq_zero (rels_le c e P (sub_mem (h.mem s) m)) (b · |>.2) l)⟩

theorem rels_ker {f : P ⟶ Y} (h : IsNull f) : rels c e (ker f) = rels c e P := by
  obtain ⟨l, k⟩ := (h.precomp (𝟙 P)).lift
  have k : val l = 1 := by simpa using congr(val $k)
  have this (b) : relations (ker f) b = relations P b :=
    le_antisymm (fun w m => by simpa [k, relations] using val_mul_mem l m) fun w m => by simpa [relations] using val_mul_mem (incl f) m
  simp only [rels, this]; rfl

def Dominates (f : F ⟶ Y) (u : P ⟶ Y) : Prop :=
  ∀ b (h : Y.ι → B), (∀ l, h l ∈ 𝒯.deg (b - Y.src l)) → val f *ᵥ h ∈ relations F b → val u *ᵥ h ∈ relations P b

variable {u : P ⟶ Y} {f : F ⟶ Y}

theorem rel_mulVec (h) : (ker (desc u f)).rel *ᵥ h =
    Sum.elim (P.rel *ᵥ (h ∘ .inl ∘ .inl) + val u *ᵥ (h ∘ .inr)) (F.rel *ᵥ (h ∘ .inl ∘ .inr) + val f *ᵥ (h ∘ .inr)) := by
  ext (_ | _) <;> simp [desc, mulVec, dotProduct]

variable (u f) in
theorem exists_right : ∃ l : ker f ⟶ ker (desc u f), ∀ v, column (val l) v = v ∘ .inr := by
  obtain ⟨l, w⟩ := IsNull.lift (f := pair 0 (incl f)) (g := desc u f) (by simpa using isNull_incl f)
  have : val l = fromCols 0 1 := by simpa [pair] using congr(val $w)
  exact ⟨l, fun v => (column_apply ..).trans (by simp [this, fromCols_mulVec])⟩

theorem Dominates.left (dom : Dominates f u) {v} (m : v ∈ relations (ker (desc u f)) b) (z : v ∘ .inr = 0) : v ∘ .inl ∈ relations P b := by
  replace m := mem_relations.1 m
  refine relations_of_local (m.1 <| .inl ·) fun j => (m.2 j).exists.imp fun k ⟨h, a, b⟩ => ?_
  rw [rel_mulVec] at b
  have y : F.rel *ᵥ _ + val f *ᵥ _ = ξ.form j ^ k • (v ∘ .inr) := congrArg (· ∘ Sum.inr) b
  rw [z, smul_zero] at y
  exact Set.mem_of_eq_of_mem (congrArg (· ∘ Sum.inl) b).symm (add_mem (mulVec_mem P.rel_mem (a <| .inl <| .inl ·))
    (dom _ _ (a <| .inr ·) (Set.mem_of_eq_of_mem (eq_neg_of_add_eq_zero_right y) (neg_mem (mulVec_mem F.rel_mem (a <| .inl <| .inr ·))))))

theorem Dominates.fine (dom : Dominates f u) (p : (rels c e P).Fine k t T) (q : (rels c e (ker f)).Fine k t T) (big : Reg (cols c e (P.sum F)).axial t)
    (reg : Reg (cols c e F).axial t) : (rels c e (ker (desc u f))).Fine k t T := by
  obtain ⟨l, hp⟩ := exists_right u f
  have hi (v) : column (val (incl (desc u f) ≫ desc (𝟙 P) 0)) v = Sum.elim v 0 := (column_apply ..).trans (by simp [desc])
  have i := hom_rels c e (incl (desc u f) ≫ desc (𝟙 P) 0)
  have o := hom_rels c e l
  have inj (v) (z : column (val (incl (desc u f) ≫ desc (𝟙 P) 0)) v = 0) : v = 0 := congrArg (· ∘ Sum.inl) ((hi v).symm.trans z)
  have zero (v) : column (val l) (column (val (incl (desc u f) ≫ desc (𝟙 P) 0)) v) = 0 := by rw [hp, hi]; rfl
  have exact (g) : o.ker.deg g ≤ ((rels c e P).deg g).map (column (val (incl (desc u f) ≫ desc (𝟙 P) 0))) := fun v ⟨m, z⟩ =>
    have z := (hp v).symm.trans z
    ⟨_, dom.left m z, by rw [hi, ← z, Sum.elim_comp_inl_inr]⟩
  have ker := (Right.reg_iso (P := (rels c e P).axial) (Q := o.ker.axial) ⟨fun m => ⟨i.axial.mem m, zero _⟩, i.axial.comm⟩ (fun _ _ v _ => inj v) fun g _ => exact g).1 p.reg
  refine Right.Short.middle ⟨i, o, fun _ _ v _ => inj v, fun _ v _ => zero v, fun g _ => exact g, fun g => onto_rels o ker big rfl (fun _ => rels_le c e _)
    (fun k v m h => relations_of_local ((mem_cols ..).1 m) fun j => ⟨k, ?_⟩) reg fun g h m => ?_⟩ p q
  · exact (congrArg (relations _) (by module : e + (g + k) • ξ.unit = _)).le (Set.mem_of_eq_of_mem (rels_pow c e _ j k v).symm (h j))
  · refine ⟨_, mulVec_mem (h := Sum.elim (Sum.elim 0 (h ∘ .inl)) (h ∘ .inr)) (Pres.ker (desc u f)).rel_mem
      (Sum.rec (Sum.rec (fun _ => zero_mem _) (m <| .inl ·)) (m <| .inr ·)), ?_⟩
    rw [hp, rel_mulVec]; exact (fromCols_mulVec ..).symm

theorem exists_lift (p : (rels c e P).Fine 1 t T) (q : (cols c e P).Fine 0 t T) {z : Finset (Fin (r + 1)) → T.V 0 → P.ι → B} :
    letI d := kos (((cols c e P).axial.pi (T.V 0) 0).axis · ^ 1)
    letI H (z : Finset (Fin (r + 1)) → T.V 0 → P.ι → B) := ∀ U, (∀ i, z U i ∈ (cols c e P).deg (t + #U)) ∧
      ∀ i, (cols c e P).mat (T.d 0) (z U) i ∈ (rels c e P).deg (t + #U + n)
    H z → (∀ U i, d z U i ∈ (rels c e P).deg (t + #U)) → ∃ y, H y ∧ ∀ U i, (d y - z) U i ∈ (rels c e P).deg (t + #U) := by
  intro h k
  let C := cols c e P
  set d := kos ((C.axial.pi (T.V 0) 0).axis · ^ 1)
  have dd (v) : d (d v) = 0 := kos_sq v
  have comm (v U) : C.mat (T.d 0) (d v U) = kos ((C.axial.pi (T.V 1) 0).axis · ^ 1) (C.mat (T.d 0) <| v ·) U := kos_map (C.hom_d T 0) v U
  obtain ⟨j, mj, ej : d j = _⟩ := p.reg.pi (e := 0) (b := t) (by simp) t le_rfl (d z) (fun U i _ => by simpa using k U i) (dd z)
  replace mj (U i) : j U i ∈ (rels c e P).deg (t + #U) := by simpa using mj U i trivial
  obtain ⟨w, mw, ew⟩ := p.cycles t le_rfl (C.mat (T.d 0) <| (z - j) ·) (fun U => ⟨fun i _ => by
    have := sub_mem ((h U).2 i) ((rels c e P).mat_mem (T.splits 0).left.cast (mj U) i)
    simp at this ⊢; exact this, (C.mat_mat _).trans (by simp [(T.splits 0).zero])⟩) (funext fun U => (comm ..).symm.trans (by simp [ej]))
  choose u mu eu using fun U : Finset (Fin (r + 1)) => q.onto le_rfl (g := t + #U * (1 : ℕ)) (by omega) ⟨fun i o => rels_le c e P ((mw U).1 i o), (mw U).2⟩
  obtain ⟨v, mv, ev : d v = _⟩ := q.cycles t le_rfl (z - j - d u) (fun U => ⟨sub_mem (fun i _ => by simpa using sub_mem ((h U).1 i) (rels_le c e P (mj U i))) (kos_mem mu U),
    (map_sub ..).trans (sub_eq_zero.2 (by rw [comm, funext eu]; exact (congrFun ew U).symm))⟩) (show d _ = 0 by simp [ej, dd])
  refine ⟨u + v, fun U => ⟨fun i => by simpa using add_mem (mu U i trivial) ((mv U).1 i trivial), fun i => ?_⟩, fun U i => by simpa [ev] using mj U i⟩
  rw [Pi.add_apply, map_add, eu, (mv U).2]; simpa using (mw U).1 i trivial

theorem Tate.fine (Θ : Tate R r) {S : Right (toric R r) M} (h : Reg S.axial (-(r + 3))) (t : 0 ≤ Θ.t) : S.Fine 0 Θ.t Θ.T := by
  have this (q : ℕ) : Long (toric R r) Θ.c (-(r + 3)) (Θ.t + q * Θ.c) (Θ.t + q * Θ.c + Θ.c) (Θ.T.d q) := by
    induction q with
    | zero =>
      have := (Long.mk (b := -(r + 3)) Θ.L (fun p => splits_mono (Θ.resolves.splits p) Θ.le) (by omega)).next (M := M) (e := Θ.t) (splits_cast Θ.first) (by omega)
      simpa using (this.1.next (M := M) (e := Θ.t + Θ.c) (splits_cast Θ.second) (by omega)).1
    | succ q h =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact (h.next (M := M) (splits_cast (Θ.T.splits q)) (by nlinarith)).1
  refine ⟨h.mono, fun q _ g l => ?_⟩
  convert ((this q).next (e := Θ.t + q * Θ.c + Θ.c + Θ.c) (splits_cast (Θ.T.splits q)) (by nlinarith)).2 S (g - (Θ.t + q * Θ.c)) h.mono using 2 <;> ring

end Arakelov.Theta.Core
