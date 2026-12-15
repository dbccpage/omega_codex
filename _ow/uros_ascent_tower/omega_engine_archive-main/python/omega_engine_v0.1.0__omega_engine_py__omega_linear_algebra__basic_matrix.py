class MatrixError(Exception):
    pass


class DimensionOverflow(MatrixError):
    def __init__(self, rows, cols):
        super().__init__(f"Matrix dimension {rows}x{cols} overflowed")


class IndexOverflow(MatrixError):
    def __init__(self, row, col, cols):
        super().__init__(f"Matrix index ({row}, {col}) with {cols} columns overflowed")


class ShapeMismatch(MatrixError):
    def __init__(self, rows, cols, length):
        super().__init__(
            f"Data length {length} does not match matrix shape {rows}x{cols}"
        )


class DimensionMismatch(MatrixError):
    def __init__(self, left, right):
        super().__init__(f"Dimension mismatch: {left} vs {right}")


class IndexOutOfBounds(MatrixError):
    def __init__(self, row, col, rows, cols):
        super().__init__(
            f"Index ({row}, {col}) is out of bounds for {rows}x{cols} matrix"
        )


class AllocationLimitExceeded(MatrixError):
    def __init__(self, requested, limit):
        super().__init__(
            f"Allocation limit exceeded: requested {requested}, limit {limit}"
        )


class InvalidOperation(MatrixError):
    pass


class CheckedMatrixError(Exception):
    def __init__(self, inner):
        super().__init__(str(inner))
        self.inner = inner


def checked_len(rows: int, cols: int) -> int:
    try:
        val = rows * cols
        if val < 0:
            raise DimensionOverflow(rows, cols)
        return val
    except OverflowError:
        raise DimensionOverflow(rows, cols)


class BasicMatrix:
    def __init__(self, rows: int, cols: int, data: list):
        self._rows = rows
        self._cols = cols
        self._data = list(data)

    @classmethod
    def from_row_major(cls, rows: int, cols: int, data: list):
        expected = checked_len(rows, cols)
        if len(data) != expected:
            raise ShapeMismatch(rows, cols, len(data))
        return cls(rows, cols, data)

    @classmethod
    def from_row_major_with_limit(cls, rows: int, cols: int, data: list, limit: int):
        expected = checked_len(rows, cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        return cls.from_row_major(rows, cols, data)

    @classmethod
    def try_from_fn(cls, rows: int, cols: int, f):
        checked_len(rows, cols)
        data = [f(r, c) for r in range(rows) for c in range(cols)]
        return cls(rows, cols, data)

    @classmethod
    def try_from_fn_result(cls, rows: int, cols: int, f):
        checked_len(rows, cols)
        data = []
        for r in range(rows):
            for c in range(cols):
                res = f(r, c)
                data.append(res)
        return cls(rows, cols, data)

    @classmethod
    def try_from_fn_with_limit(cls, rows: int, cols: int, limit: int, f):
        expected = checked_len(rows, cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        return cls.try_from_fn(rows, cols, f)

    @classmethod
    def try_from_fn_result_with_limit(cls, rows: int, cols: int, limit: int, f):
        expected = checked_len(rows, cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        data = []
        for r in range(rows):
            for c in range(cols):
                data.append(f(r, c))
        return cls(rows, cols, data)

    def shape(self):
        return (self._rows, self._cols)

    def rows(self):
        return self._rows

    def cols(self):
        return self._cols

    def as_slice(self):
        return self._data

    def _index(self, row: int, col: int) -> int:
        if row < 0 or row >= self._rows or col < 0 or col >= self._cols:
            raise IndexOutOfBounds(row, col, self._rows, self._cols)
        return row * self._cols + col

    def get(self, row: int, col: int):
        idx = self._index(row, col)
        return self._data[idx]

    def set(self, row: int, col: int, value):
        idx = self._index(row, col)
        self._data[idx] = value

    def try_transpose(self):
        # Transpose row-major matrix
        t_data = [self.get(c, r) for r in range(self._cols) for c in range(self._rows)]
        return BasicMatrix(self._cols, self._rows, t_data)

    def map(self, f):
        return BasicMatrix(self._rows, self._cols, [f(x) for x in self._data])

    def try_map(self, f):
        return BasicMatrix(self._rows, self._cols, [f(x) for x in self._data])

    @classmethod
    def zero(cls, rows: int, cols: int, zero_val=0):
        length = checked_len(rows, cols)
        return cls(rows, cols, [zero_val] * length)

    def mul(self, rhs: "BasicMatrix"):
        if self._cols != rhs._rows:
            raise DimensionMismatch(self.shape(), rhs.shape())

        data = []
        for r in range(self._rows):
            for c in range(rhs._cols):
                val = sum(self.get(r, k) * rhs.get(k, c) for k in range(self._cols))
                data.append(val)
        return BasicMatrix(self._rows, rhs._cols, data)

    def mul_vec(self, v: list):
        if self._cols != len(v):
            raise DimensionMismatch(self.shape(), (len(v), 1))

        out = []
        for r in range(self._rows):
            val = sum(self.get(r, c) * v[c] for c in range(self._cols))
            out.append(val)
        return out

    def add(self, rhs: "BasicMatrix"):
        if self.shape() != rhs.shape():
            raise DimensionMismatch(self.shape(), rhs.shape())
        data = [self._data[i] + rhs._data[i] for i in range(len(self._data))]
        return BasicMatrix(self._rows, self._cols, data)

    def sub(self, rhs: "BasicMatrix"):
        if self.shape() != rhs.shape():
            raise DimensionMismatch(self.shape(), rhs.shape())
        data = [self._data[i] - rhs._data[i] for i in range(len(self._data))]
        return BasicMatrix(self._rows, self._cols, data)

    def checked_add(self, rhs: "BasicMatrix"):
        return self.add(rhs)

    def checked_sub(self, rhs: "BasicMatrix"):
        return self.sub(rhs)

    def checked_mul(self, rhs: "BasicMatrix"):
        return self.mul(rhs)

    def checked_mul_vec(self, v: list):
        return self.mul_vec(v)

    def checked_add_with_limit(self, rhs: "BasicMatrix", limit: int):
        expected = checked_len(self._rows, self._cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        return self.add(rhs)

    def checked_sub_with_limit(self, rhs: "BasicMatrix", limit: int):
        expected = checked_len(self._rows, self._cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        return self.sub(rhs)

    def checked_mul_with_limit(self, rhs: "BasicMatrix", limit: int):
        expected = checked_len(self._rows, rhs._cols)
        if expected > limit:
            raise AllocationLimitExceeded(expected, limit)
        return self.mul(rhs)

    def checked_mul_vec_with_limit(self, v: list, limit: int):
        if self._rows > limit:
            raise AllocationLimitExceeded(self._rows, limit)
        return self.mul_vec(v)
